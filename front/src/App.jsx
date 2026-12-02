import { useMemo, useRef, useState, useEffect } from "react";

const API_ENDPOINT = "/api/sendPremise";
const RESET_ENDPOINT = "/api/reset";

const INITIAL_ASSISTANT_MESSAGE = {
  role: "assistant",
  text: "Listo para recibir premisas. Escribe una oracion compatible"
};

function formatTimestamp(date) {
  return new Intl.DateTimeFormat("es-AR", {
    hour: "2-digit",
    minute: "2-digit"
  }).format(date);
}

function normalizeResponseText(text) {
  if (typeof text !== "string") return "Sin respuesta textual.";

  // Fix common mojibake when UTF-8 bytes are decoded as Latin-1.
  return text
    .replaceAll("âˆ€", "∀")
    .replaceAll("âˆƒ", "∃")
    .replaceAll("â†’", "→")
    .replaceAll("âˆ§", "∧")
    .replaceAll("âˆ¨", "∨")
    .replaceAll("â‰¡", "↔")
    .replaceAll("â‰¥", "≥")
    .replaceAll("â‰¤", "≤")
    .replaceAll("âˆ¼", "¬")
    .replaceAll("Ã±", "ñ")
    .replaceAll("Ã¡", "á")
    .replaceAll("Ã©", "é")
    .replaceAll("Ã­", "í")
    .replaceAll("Ã³", "ó")
    .replaceAll("Ãº", "ú")
    .replaceAll("Ã", "Á")
    .replaceAll("Ã‰", "É")
    .replaceAll("Ã", "Í")
    .replaceAll("Ã“", "Ó")
    .replaceAll("Ãš", "Ú")
    .replaceAll("â‰ ", "!=")
    .replaceAll("Â", "")
    .trim();
}

function normalizedLabel(label) {
  return label
    .normalize("NFD")
    .replace(/[\u0300-\u036f]/g, "")
    .toLowerCase();
}

function formatFolFormula(value) {
  const raw = normalizeResponseText(value)
    .replace(/\bforall\s*([A-Za-z_][A-Za-z0-9_]*)\s*\./g, "∀$1.")
    .replace(/\bexists\s*([A-Za-z_][A-Za-z0-9_]*)\s*\./g, "∃$1.")
    .replace(/\bforall\b/g, "∀")
    .replace(/\bexists\b/g, "∃")
    .replace(/\band\b/g, "∧")
    .replace(/\bor\b/g, "∨")
    .replace(/\bnot\b/g, "¬")
    .replace(/<->/g, "↔")
    .replace(/->/g, "→")
    .replace(/\s+/g, " ")
    .trim();

  return raw;
}

function parsePrologTerm(input) {
  if (typeof input !== "string") return null;

  let i = 0;
  const src = input.trim();

  function skipSpaces() {
    while (i < src.length && /\s/.test(src[i])) i += 1;
  }

  function readToken() {
    skipSpaces();
    if (i >= src.length) return "";

    if (src[i] === "'") {
      let out = "'";
      i += 1;
      while (i < src.length) {
        const ch = src[i];
        out += ch;
        i += 1;
        if (ch === "'") break;
      }
      return out;
    }

    let start = i;
    while (i < src.length && !/[\s(),]/.test(src[i])) i += 1;
    return src.slice(start, i);
  }

  function parseNode() {
    skipSpaces();
    const name = readToken();
    if (!name) return null;

    skipSpaces();
    const node = { name, args: [] };

    if (src[i] !== "(") {
      return node;
    }

    i += 1;
    skipSpaces();

    while (i < src.length && src[i] !== ")") {
      const child = parseNode();
      if (!child) return null;
      node.args.push(child);
      skipSpaces();
      if (src[i] === ",") {
        i += 1;
        skipSpaces();
      } else if (src[i] !== ")") {
        return null;
      }
    }

    if (src[i] !== ")") return null;
    i += 1;
    return node;
  }

  const parsed = parseNode();
  if (!parsed) return null;

  skipSpaces();
  if (i !== src.length) return null;

  return parsed;
}

function isTreeField(label) {
  const normalized = normalizedLabel(label);
  return normalized.includes("arbol sintactico") || normalized.includes("traza de refutacion");
}

function isTermField(label) {
  const normalized = normalizedLabel(label);
  return normalized.includes("termino prolog");
}

function isFolField(label) {
  const normalized = normalizedLabel(label);
  return normalized.includes("formula fol");
}

function PrologTree({ node, path = "0" }) {
  if (!node) return null;

  return (
    <li className="tree-node" data-path={path}>
      <div className="tree-head">
        <span className="tree-name">{node.name}</span>
      </div>

      {node.args.length > 0 && (
        <ul className="tree-children">
          {node.args.map((child, idx) => (
            <PrologTree key={`${path}-${idx}`} node={child} path={`${path}-${idx}`} />
          ))}
        </ul>
      )}
    </li>
  );
}

function ReportField({ item }) {
  const showTree = isTreeField(item.label);
  const showTermTree = isTermField(item.label);
  const showFormula = isFolField(item.label);
  const parsedTree = showTree ? parsePrologTerm(item.value) : null;
  const parsedTermTree = showTermTree ? parsePrologTerm(item.value) : null;
  const formattedFol = showFormula ? formatFolFormula(item.value) : null;

  return (
    <section className="report-item" key={`${item.label}-${item.value.slice(0, 20)}`}>
      <h3>{item.label}</h3>

      {parsedTree ? (
        <div className="tree-wrap" role="tree" aria-label={item.label}>
          <ul className="tree-root">
            <PrologTree node={parsedTree} />
          </ul>
        </div>
      ) : parsedTermTree ? (
        <>
          <div className="tree-wrap" role="tree" aria-label={item.label}>
            <ul className="tree-root">
              <PrologTree node={parsedTermTree} />
            </ul>
          </div>
          <code className="logic-inline">{item.value}</code>
        </>
      ) : formattedFol ? (
        <code className="logic-formula">{formattedFol}</code>
      ) : (
        <p>{item.value}</p>
      )}
    </section>
  );
}

function parseMontagueReport(rawText) {
  const text = normalizeResponseText(rawText);
  const statusMatch = text.match(/^\s*\[([^\]]+)\]/m);
  const status = statusMatch?.[1] ?? null;

  const fields = [];
  const pattern = /-\s*([^:]+):\s*([\s\S]*?)(?=\s+-\s*[^:]+:\s*|$)/g;
  let match;

  while ((match = pattern.exec(text)) !== null) {
    fields.push({
      label: match[1].trim(),
      value: match[2].replace(/\s+/g, " ").trim()
    });
  }

  if (!status && fields.length === 0) {
    return null;
  }

  return {
    status,
    fields,
    raw: text
  };
}

function ReportMessage({ report }) {
  const isAccepted = (report.status ?? "").toUpperCase().includes("ACEPTADA");
  const isRejected = (report.status ?? "").toUpperCase().includes("RECHAZADA");
  const isError = (report.status ?? "").toUpperCase().includes("ERROR");

  return (
    <div className="report">
      {report.status && (
        <div
          className={`report-status ${
            isAccepted ? "report-status-ok" : isRejected || isError ? "report-status-bad" : ""
          }`}
        >
          {report.status}
        </div>
      )}

      {report.fields.length > 0 ? (
        <div className="report-grid">
          {report.fields.map((item) => (
            <ReportField key={`${item.label}-${item.value.slice(0, 20)}`} item={item} />
          ))}
        </div>
      ) : (
        <p>{report.raw}</p>
      )}
    </div>
  );
}

export default function App() {
  const [input, setInput] = useState("");
  const [isSending, setIsSending] = useState(false);
  const [isResetting, setIsResetting] = useState(false);
  const [messages, setMessages] = useState([
    {
      id: crypto.randomUUID(),
      role: INITIAL_ASSISTANT_MESSAGE.role,
      text: INITIAL_ASSISTANT_MESSAGE.text,
      time: new Date()
    }
  ]);

  const listRef = useRef(null);
  const didAutoReset = useRef(false);

  const canSend = useMemo(() => input.trim().length > 0 && !isSending, [input, isSending]);

  useEffect(() => {
    if (!listRef.current) return;
    listRef.current.scrollTop = listRef.current.scrollHeight;
  }, [messages, isSending]);

  async function resetMontague(showConfirmation = true) {
    if (isResetting) return;
    setIsResetting(true);

    try {
      const response = await fetch(RESET_ENDPOINT, {
        method: "POST",
        headers: {
          "Content-Type": "application/json"
        }
      });

      const payload = await response.json();
      if (!response.ok || payload?.ok === false) {
        throw new Error(payload?.error ?? "No se pudo reiniciar la KB.");
      }

      const baseMessage = {
        id: crypto.randomUUID(),
        role: INITIAL_ASSISTANT_MESSAGE.role,
        text: INITIAL_ASSISTANT_MESSAGE.text,
        time: new Date()
      };

      if (!showConfirmation) {
        setMessages([baseMessage]);
      } else {
        setMessages([
          baseMessage,
          {
            id: crypto.randomUUID(),
            role: "assistant",
            text: "Memoria reiniciada. La KB de Montague esta limpia.",
            time: new Date()
          }
        ]);
      }
    } catch (error) {
      setMessages((prev) => [
        ...prev,
        {
          id: crypto.randomUUID(),
          role: "assistant",
          text: `Error al reiniciar: ${error.message}`,
          time: new Date(),
          isError: true
        }
      ]);
    } finally {
      setIsResetting(false);
    }
  }

  useEffect(() => {
    if (didAutoReset.current) return;
    didAutoReset.current = true;
    resetMontague(false);
  }, []);

  async function sendPremise() {
    const premise = input.trim();
    if (!premise || isSending) return;

    const userMessage = {
      id: crypto.randomUUID(),
      role: "user",
      text: premise,
      time: new Date()
    };

    setMessages((prev) => [...prev, userMessage]);
    setInput("");
    setIsSending(true);

    try {
      const response = await fetch(API_ENDPOINT, {
        method: "POST",
        headers: {
          "Content-Type": "application/json"
        },
        body: JSON.stringify({ premise })
      });

      const payload = await response.json();

      if (!response.ok || payload?.ok === false) {
        const apiError = payload?.error ?? "La API devolvio un error inesperado.";
        throw new Error(apiError);
      }

      const output = normalizeResponseText(payload?.output);
      const report = parseMontagueReport(output);

      setMessages((prev) => [
        ...prev,
        {
          id: crypto.randomUUID(),
          role: "assistant",
          text: output,
          report,
          time: new Date()
        }
      ]);
    } catch (error) {
      setMessages((prev) => [
        ...prev,
        {
          id: crypto.randomUUID(),
          role: "assistant",
          text: `Error: ${error.message}`,
          time: new Date(),
          isError: true
        }
      ]);
    } finally {
      setIsSending(false);
    }
  }

  function onSubmit(event) {
    event.preventDefault();
    sendPremise();
  }

  function onKeyDown(event) {
    if (event.key === "Enter" && !event.shiftKey) {
      event.preventDefault();
      sendPremise();
    }
  }

  return (
    <main className="app-shell">
      <section className="chat-card">
        <header className="chat-header">
          <div className="header-topline">
            <div className="badge">Montague Compiler</div>
            <button
              type="button"
              className="reset-button"
              onClick={() => resetMontague(true)}
              disabled={isResetting || isSending}
            >
              {isResetting ? "Reiniciando..." : "Reset"}
            </button>
          </div>
          <h1>Chat de Premisas</h1>
          <p>Envia una premisa y recibe la respuesta semantica de Prolog.</p>
        </header>

        <div className="chat-list" ref={listRef}>
          {messages.map((message) => (
            <article
              key={message.id}
              className={`bubble ${message.role === "user" ? "bubble-user" : "bubble-assistant"} ${
                message.isError ? "bubble-error" : ""
              }`}
            >
              <div className="bubble-role">{message.role === "user" ? "Vos" : "API"}</div>
              {message.report && !message.isError ? <ReportMessage report={message.report} /> : <p>{message.text}</p>}
              <time>{formatTimestamp(message.time)}</time>
            </article>
          ))}

          {isSending && (
            <article className="bubble bubble-assistant bubble-loading">
              <div className="bubble-role">API</div>
              <p>Procesando premisa...</p>
            </article>
          )}
        </div>

        <form className="composer" onSubmit={onSubmit}>
          <textarea
            value={input}
            onChange={(event) => setInput(event.target.value)}
            onKeyDown={onKeyDown}
            placeholder="Escribi una premisa. Ejemplo: Turing es un cientifico"
            rows={2}
          />
          <button type="submit" disabled={!canSend}>
            Enviar
          </button>
        </form>
      </section>
    </main>
  );
}
