# respuesta_fija.py  ---  el control mas tonto: la misma demostracion para todas las preguntas
# Uso:  python3 respuesta_fija.py bench_AB.json "by (induct a) auto" > fija_AB.json
# Sirve para medir el benchmark, no el asistente: lo que esta linea resuelve
# no necesitaba ni modelo ni corpus.
import json, sys

if len(sys.argv) != 3:
    sys.exit('Uso: python3 respuesta_fija.py benchmark.json "by auto" > respuestas.json')
preguntas = json.load(open(sys.argv[1], encoding="utf-8"))
json.dump({p["id"]: sys.argv[2] for p in preguntas}, sys.stdout, ensure_ascii=False, indent=1)
print(f"{len(preguntas)} respuestas iguales: {sys.argv[2]}", file=sys.stderr)
