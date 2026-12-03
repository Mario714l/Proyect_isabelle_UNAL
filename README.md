# Asistente de Demostraciones en Isabelle/HOL — Grupo 1

**Integrantes:**
- Luis Mario Hoyos Morales
- Nicolás Giraldo Guarín
- Juan Andrés Pastas

Proyecto final de Demostración Asistida por Ordenador: evaluación de un asistente de demostraciones en **Isabelle/HOL (2025-2)** basado en **RAG** y verificación iterativa usando el modelo local **`gemma3:4b`** (vía Ollama).

## Estructura del repositorio

- `ConjuntoDatos/`: Material del curso indexado (43 fuentes: diapositivas, *handouts*, libros de Isabelle/HOL y teorías `.thy`).
- `Recursos/`: Scripts de evaluación y diagnóstico (`verificador.py`, `evaluar.py`, `comparar_enunciados.py`, `tabla.py`, `errores.py`).
- `semana1/taller/`: Línea base sin contexto (`config1.jsonl`, `informe_c1.json`).
- `semana2/taller/`: Indexación del corpus (`indice.json`, 2.286 fragmentos) y evaluación con RAG (`config2.jsonl`, `informe_c2.json`).
- `semana3/taller/`: Asistente con bucle de verificación iterativa (`config3.jsonl`, `control.jsonl`, `informe_c3.json`, `informe_control.json`).
- `semana4/taller/`: Evaluación en el dominio de conjuntos y relaciones (`CJ.jsonl`, `informe_CJ.json`, `informe_fija_CJ.json`, `Soluciones_conjuntos.thy`).
- `mis_soluciones/`: Copia de las soluciones verificadas (`Soluciones_conjuntos.thy`).

## Requisitos e instalación desde cero

1. **Isabelle 2025-2:** Instalar Isabelle y configurar la variable de entorno `ISABELLE` apuntando al ejecutable (`isabelle.exe`).
2. **Python 3.10+:** Tener Python instalado para ejecutar los scripts de indexación, consulta y evaluación.
3. **Ollama y modelo local:** Instalar [Ollama](https://ollama.com) y descargar el modelo utilizado en los experimentos:
   ```powershell
   ollama pull gemma3:4b