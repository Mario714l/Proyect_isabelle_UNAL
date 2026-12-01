# respuestas_de.py  ---  las soluciones de su equipo, en el formato de respuestas
# Uso:  python3 respuestas_de.py mis_soluciones.thy EQ3 > resp_EQ3.json
# Toma, de cada 'lemma ejercicio_...', la demostracion que va despues del
# enunciado. Con evaluar.py sirve para comprobar que su benchmark se puede
# resolver tal como lo va a ver Isabelle: contexto + enunciado + demostracion.
import json, os, re, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "Recursos"))
from construir_benchmark import RE_LEMA          # el mismo patron con el que se arma el benchmark

if len(sys.argv) != 3:
    sys.exit("Uso: python3 respuestas_de.py soluciones.thy ETIQUETA > respuestas.json")
texto = open(sys.argv[1], encoding="utf-8").read()

# la demostracion termina donde empieza el siguiente comando de nivel superior
FIN = re.compile(r"^(?:text|lemma|theorem|corollary|definition|fun|primrec|datatype|"
                 r"value|section|subsection|chapter|end)\b", re.M)
respuestas = {}
for m in RE_LEMA.finditer(texto):
    resto = texto[m.end():]
    f = FIN.search(resto)
    prueba = (resto[:f.start()] if f else resto).strip()
    respuestas[f"{sys.argv[2]}/{m.group(1)}"] = prueba
json.dump(respuestas, sys.stdout, ensure_ascii=False, indent=1)
print(f"{len(respuestas)} demostraciones", file=sys.stderr)
