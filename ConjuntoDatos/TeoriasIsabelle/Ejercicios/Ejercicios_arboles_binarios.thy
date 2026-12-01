(* Árboles binarios --- ejercicios.
   Basados en la teoría vista en clase isabelle/Arboles_binarios.thy, que
   sigue las relaciones de ejercicios de José A. Alonso Jiménez
   (Universidad de Sevilla), licencia CC BY-NC-SA 2.5 España. Esta obra
   derivada conserva la licencia.
   Dificultad: [*] básico, [**] medio, [***] avanzado. *)

theory Ejercicios_arboles_binarios
  imports Main
begin

chapter \<open>Árboles binarios --- ejercicios\<close>

text \<open>
  Instrucciones:
  \<^item> Sustituya cada \<open>oops\<close> por una demostración.
  \<^item> Antes de demostrar, pruebe el enunciado con \<open>value\<close> en algunos
    árboles, o con \<open>quickcheck\<close>.
  \<^item> Donde se pida demostración detallada, escriba la cadena de
    igualdades con \<open>also\<close> y \<open>finally\<close>, como en clase.
  \<^item> Puede usar, en cualquier ejercicio, los lemas de clase y los de
    ejercicios anteriores.
\<close>

section \<open>Definiciones vistas en clase\<close>

text \<open>Son las mismas de la teoría de clase. No las modifique.\<close>

datatype 'a arbol = H "'a" | N "'a" "'a arbol" "'a arbol"

fun preOrden :: "'a arbol \<Rightarrow> 'a list" where
  "preOrden (H x) = [x]"
| "preOrden (N x i d) = x # (preOrden i @ preOrden d)"

fun postOrden :: "'a arbol \<Rightarrow> 'a list" where
  "postOrden (H x) = [x]"
| "postOrden (N x i d) = postOrden i @ postOrden d @ [x]"

fun inOrden :: "'a arbol \<Rightarrow> 'a list" where
  "inOrden (H x) = [x]"
| "inOrden (N x i d) = inOrden i @ [x] @ inOrden d"

fun espejo :: "'a arbol \<Rightarrow> 'a arbol" where
  "espejo (H x) = H x"
| "espejo (N x i d) = N x (espejo d) (espejo i)"

fun raiz :: "'a arbol \<Rightarrow> 'a" where
  "raiz (H x) = x"
| "raiz (N x i d) = x"

fun extremo_izquierda :: "'a arbol \<Rightarrow> 'a" where
  "extremo_izquierda (H x) = x"
| "extremo_izquierda (N x i d) = extremo_izquierda i"

fun extremo_derecha :: "'a arbol \<Rightarrow> 'a" where
  "extremo_derecha (H x) = x"
| "extremo_derecha (N x i d) = extremo_derecha d"

fun num_elementos :: "'a arbol \<Rightarrow> nat" where
  "num_elementos (H x) = 1"
| "num_elementos (N x i d) = 1 + num_elementos i + num_elementos d"

fun positivos :: "nat arbol \<Rightarrow> nat" where
  "positivos (H a) = (if a > 0 then 1 else 0)"
| "positivos (N x i d) = (if x > 0 then 1 + positivos i + positivos d
                          else positivos i + positivos d)"

text \<open>Los lemas de clase (ejercicios 6, 7 y 8), para poder usarlos:\<close>

lemma clase_pre_espejo: "preOrden (espejo a) = rev (postOrden a)"
  by (induct a) auto

lemma clase_post_espejo: "postOrden (espejo a) = rev (preOrden a)"
  by (induct a) auto

lemma clase_in_espejo: "inOrden (espejo a) = rev (inOrden a)"
  by (induct a) auto

text \<open>
  Una función nueva, que se usa en la Parte B: la profundidad de un árbol
  es la longitud del camino más largo desde la raíz hasta una hoja. Una
  hoja tiene profundidad 0.
\<close>

fun profundidad :: "'a arbol \<Rightarrow> nat" where
  "profundidad (H x) = 0"
| "profundidad (N x i d) = 1 + max (profundidad i) (profundidad d)"

value "profundidad (N e (N c (H a) (H d)) (N g (H f) (H h)))"


section \<open>Parte A --- Espejo y recorridos\<close>

text \<open>
  Ejercicio A1 [*]. El espejo del espejo es el árbol original.
  Demostración estructurada: \<open>proof (induct a)\<close>, con un caso para
  \<open>H\<close> y otro para \<open>N\<close>; en el caso \<open>N\<close>, la cadena de igualdades con
  \<open>also\<close> y \<open>finally\<close>, y las hipótesis de inducción como \<open>N.hyps\<close>.
\<close>
lemma ejercicio_A1: "espejo (espejo a) = a"
  oops

text \<open>
  Ejercicio A2 [*]. El espejo tiene los mismos elementos.
\<close>
lemma ejercicio_A2: "num_elementos (espejo a) = num_elementos a"
  oops

text \<open>
  Ejercicio A3 [*]. El recorrido en preorden pasa por todos los
  elementos.
\<close>
lemma ejercicio_A3: "length (preOrden a) = num_elementos a"
  oops

text \<open>
  Ejercicio A4 [**]. Lo mismo para el recorrido en postorden, pero
  \<^bold>\<open>sin inducción\<close>: use el lema de clase \<open>clase_pre_espejo\<close> y los
  ejercicios A2 y A3, en una cadena de igualdades.
\<close>
lemma ejercicio_A4: "length (postOrden a) = num_elementos a"
  oops

text \<open>
  Ejercicio A5 [*]. Los recorridos en orden y en preorden visitan los
  mismos elementos (en distinto orden). \<open>set xs\<close> es el conjunto de
  los elementos de la lista \<open>xs\<close>.
\<close>
lemma ejercicio_A5: "set (inOrden a) = set (preOrden a)"
  oops

text \<open>
  Ejercicio A6 [**]. \<questiondown>Es cierto que el espejo conserva el extremo
  izquierdo? Compruébelo con \<open>quickcheck\<close> y escriba, en un \<open>text\<close>, el
  contraejemplo que encuentre.
\<close>
lemma "extremo_izquierda (espejo a) = extremo_izquierda a"
  oops

text \<open>Corrija el enunciado y demuéstrelo:\<close>
lemma ejercicio_A6: "extremo_izquierda (espejo a) = extremo_derecha a"
  oops

text \<open>
  Ejercicio A7 [**]. El primer elemento del recorrido en postorden es el
  extremo izquierdo. Necesitará saber que el recorrido no es vacío
  (A7a), como el lema \<open>in_orden_novacio\<close> de clase.
\<close>
lemma ejercicio_A7a: "postOrden a \<noteq> []"
  oops

lemma ejercicio_A7: "hd (postOrden a) = extremo_izquierda a"
  oops

text \<open>
  Ejercicio A8 [**]. El último elemento del recorrido en preorden es el
  extremo derecho.
\<close>
lemma ejercicio_A8a: "preOrden a \<noteq> []"
  oops

lemma ejercicio_A8: "last (preOrden a) = extremo_derecha a"
  oops


section \<open>Parte B --- Medidas y forma de un árbol\<close>

text \<open>
  Ejercicio B1 [**]. Defina las funciones
    \<open>hojas :: 'a arbol \<Rightarrow> nat\<close>     (número de hojas \<open>H\<close>)
    \<open>internos :: 'a arbol \<Rightarrow> nat\<close>  (número de nodos \<open>N\<close>)
  Por ejemplo, el árbol de clase
    \<open>N e (N c (H a) (H d)) (N g (H f) (H h))\<close>
  tiene 4 hojas y 3 nodos internos. Sustituya las declaraciones
  \<open>consts\<close> por sus definiciones con \<open>fun\<close>, pruébelas con \<open>value\<close> y
  demuestre que en estos árboles siempre hay una hoja más que nodos
  internos.
\<close>
consts hojas :: "'a arbol \<Rightarrow> nat"
consts internos :: "'a arbol \<Rightarrow> nat"

lemma ejercicio_B1: "hojas a = internos a + 1"
  oops

text \<open>
  Ejercicio B2 [*]. Cada elemento está en una hoja o en un nodo interno.
\<close>
lemma ejercicio_B2: "num_elementos a = hojas a + internos a"
  oops

text \<open>
  Ejercicio B3 [**]. Todo árbol tiene un número impar de elementos.
  Hágalo \<^bold>\<open>sin inducción\<close>, con B1 y B2.
\<close>
lemma ejercicio_B3: "odd (num_elementos a)"
  oops

text \<open>
  Ejercicio B4 [*]. El espejo tiene la misma profundidad.
\<close>
lemma ejercicio_B4: "profundidad (espejo a) = profundidad a"
  oops

text \<open>
  Ejercicio B5 [***]. Un árbol de profundidad \<open>p\<close> tiene a lo sumo
  \<open>2^p\<close> hojas. Sugerencia: en el caso \<open>N x i d\<close>, llame
  \<open>?m\<close> a \<open>max (profundidad i) (profundidad d)\<close> con \<open>let\<close>, y use
  \<open>power_increasing\<close> (\<open>thm power_increasing\<close>) para comparar
  \<open>2 ^ profundidad i\<close> con \<open>2 ^ ?m\<close>.
\<close>
lemma ejercicio_B5: "hojas a \<le> 2 ^ profundidad a"
  oops

text \<open>
  Ejercicio B6 [***]. Un árbol de profundidad \<open>p\<close> tiene a lo sumo
  \<open>2^(p+1) - 1\<close> elementos. Para no restar en los naturales, se enuncia
  sumando 1 a la izquierda.
\<close>
lemma ejercicio_B6: "num_elementos a + 1 \<le> 2 ^ (profundidad a + 1)"
  oops

text \<open>
  Ejercicio B7 [**]. Defina la función
    \<open>completo :: nat \<Rightarrow> 'a \<Rightarrow> 'a arbol\<close>
  tal que \<open>completo n x\<close> es el árbol de profundidad \<open>n\<close> con todas sus
  hojas a profundidad \<open>n\<close> y \<open>x\<close> en todos sus nodos. Por ejemplo,
    \<open>completo 2 0 = N 0 (N 0 (H 0) (H 0)) (N 0 (H 0) (H 0))\<close>.
  Demuestre que tiene profundidad \<open>n\<close> (B7a) y que alcanza la cota del
  ejercicio B6 (B7b). Sugerencia: inducción sobre \<open>n\<close>.
\<close>
consts completo :: "nat \<Rightarrow> 'a \<Rightarrow> 'a arbol"

lemma ejercicio_B7a: "profundidad (completo n x) = n"
  oops

lemma ejercicio_B7b: "num_elementos (completo n x) + 1 = 2 ^ (n + 1)"
  oops


section \<open>Parte C --- Orden superior y acumuladores\<close>

text \<open>
  Ejercicio C1 [**]. Defina la función
    \<open>mapa :: ('a \<Rightarrow> 'b) \<Rightarrow> 'a arbol \<Rightarrow> 'b arbol\<close>
  que aplica \<open>f\<close> a todos los elementos del árbol, como \<open>map\<close> en las
  listas. Por ejemplo,
    \<open>mapa (\<lambda>x. x*x) (N 3 (H 1) (H 2)) = N 9 (H 1) (H 4)\<close>.
  Demuestre que recorrer el árbol transformado es transformar el
  recorrido (C1a), y que \<open>mapa\<close> conmuta con \<open>espejo\<close> (C1b).
\<close>
consts mapa :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a arbol \<Rightarrow> 'b arbol"

lemma ejercicio_C1a: "preOrden (mapa f a) = map f (preOrden a)"
  oops

lemma ejercicio_C1b: "espejo (mapa f a) = mapa f (espejo a)"
  oops

text \<open>
  Ejercicio C2 [**]. La función \<open>positivos\<close> de clase cuenta los
  elementos positivos. Demuestre que es lo mismo que filtrar el
  recorrido en preorden y medir el resultado.
\<close>
lemma ejercicio_C2: "positivos a = length (filter (\<lambda>x. 0 < x) (preOrden a))"
  oops

text \<open>
  Ejercicio C3 [***]. \<open>preOrden\<close> hace un \<open>@\<close> en cada nodo. Esta versión
  con acumulador no concatena: va construyendo la lista de derecha a
  izquierda.
\<close>
fun preOrdenAc :: "'a arbol \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "preOrdenAc (H x) xs = x # xs"
| "preOrdenAc (N x i d) xs = x # preOrdenAc i (preOrdenAc d xs)"

text \<open>
  Demuestre que calcula lo mismo que \<open>preOrden\<close>. La inducción directa
  sobre C3 se atasca: demuestre antes el enunciado general C3a.
  Sugerencia: \<open>induct a arbitrary: xs\<close>.
\<close>
lemma ejercicio_C3a: "preOrdenAc a xs = preOrden a @ xs"
  oops

lemma ejercicio_C3: "preOrdenAc a [] = preOrden a"
  oops

text \<open>
  Ejercicio C4 [***]. \<questiondown>Determina el recorrido en orden al árbol? Es
  decir, \<questiondown>si dos árboles tienen el mismo recorrido en orden, son
  iguales? Compruébelo con \<open>quickcheck\<close>.
\<close>
lemma "inOrden a = inOrden b \<Longrightarrow> a = b"
  oops

text \<open>
  Demuestre que existen dos árboles distintos con el mismo recorrido en
  orden. Sugerencia: busque a mano dos árboles de cinco elementos con el
  recorrido \<open>[a,b,c,d,e]\<close>; en la demostración, póngales nombre con
  \<open>let\<close> y termine con \<open>blast\<close>, o use \<open>exI\<close> dos veces.
\<close>
lemma ejercicio_C4: "\<exists>a b :: 'c arbol. a \<noteq> b \<and> inOrden a = inOrden b"
  oops

end
