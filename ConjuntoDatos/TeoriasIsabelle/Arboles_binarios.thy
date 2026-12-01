(* Arboles_binarios
   Ejercicios sobre recorridos de arboles binarios, en el formato de las
   relaciones de ejercicios de:

     Jose A. Alonso Jimenez. Razonamiento automatico. Grupo de Logica
     Computacional, Universidad de Sevilla. Licencia CC BY-NC-SA 2.5 Espana.

   Adaptado a Isabelle2025-2 para el curso Razonamiento Automatico. La
   obra derivada conserva la licencia CC BY-NC-SA 2.5. *)

theory Arboles_binarios
imports Main
begin
text \<open>
---------------------------------------------------------------------
Ejercicio 1. Definir el tipo de datos arbol para representar los
árboles binarios que tiene información en los nodos y en las hojas.
Por ejemplo, el árbol
                              e
                             / \
                            /   \
                           c     g
                          / \   / \
                         a   d f   h
se representa por "N e (N c (H a) (H d)) (N g (H f) (H h))".
---------------------------------------------------------------------
\<close>

datatype 'a arbol = H "'a" | N "'a" "'a arbol" "'a arbol"
value "N e (N c (H a) (H d)) (N g (H f) (H h))"

text \<open> Método de inducción sobre árboles\<close> 

thm  arbol.induct

text \<open>
---------------------------------------------------------------------
Ejercicio 2. Definir la función 
                    preOrden :: "'a arbol \<Rightarrow> 'a list"
tal que (preOrden a) es el recorrido pre orden del árbol a.
Por ejemplo,
preOrden (N e (N c (H a) (H d)) (N g (H f) (H h))) = [e,c,a,d,g,f,h]
---------------------------------------------------------------------
\<close>

fun preOrden :: "'a arbol \<Rightarrow> 'a list" where
"preOrden (H x) = [x]"
| "preOrden (N x i d) = x#((preOrden i)@(preOrden d))"

value "preOrden (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open>"= [e,c,a,d,g,f,h]"\<close>

text \<open>
---------------------------------------------------------------------
Ejercicio 3. Definir la función
                   postOrden :: "'a arbol \<Rightarrow> 'a list"
tal que (postOrden a) es el recorrido post orden del árbol a. 
Por ejemplo,
postOrden (N e (N c (H a) (H d)) (N g (H f) (H h))) = [a,d,c,f,h,g,e]
---------------------------------------------------------------------
\<close>
fun postOrden :: "'a arbol \<Rightarrow> 'a list" where
"postOrden (H x) = [x]"
| "postOrden (N x i d) = (postOrden i)@(postOrden d)@[x]"
value "postOrden (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open>"[a,d,c,f,h,g,e]"\<close>

text \<open>
---------------------------------------------------------------------
Ejercicio 4. Definir la función
                      inOrden :: "'a arbol \<Rightarrow> 'a list"
tal que (inOrden a) es el recorrido in orden del árbol a. Por
ejemplo,
inOrden (N e (N c (H a) (H d)) (N g (H f) (H h))) = [a,c,d,e,f,g,h]
---------------------------------------------------------------------
\<close>
fun inOrden :: "'a arbol \<Rightarrow> 'a list" where
"inOrden (H x) = [x]"
| "inOrden (N x i d) = (inOrden i)@[x]@(inOrden d)"
value "inOrden (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open> "[a,c,d,e,f,g,h]"\<close>

text \<open>
---------------------------------------------------------------------
Ejercicio 5. Definir la función
                   espejo :: "'a arbol \<Rightarrow> 'a arbol"
tal que (espejo a) es la imagen especular del árbol a.
Por ejemplo,
espejo (N e (N c (H a) (H d)) (N g (H f) (H h))) = N e (N g (H h) (H f)) (N c (H d) (H a))
---------------------------------------------------------------------
\<close>
fun espejo :: "'a arbol \<Rightarrow> 'a arbol" where
"espejo (H x) = (H x)"
| "espejo (N x i d) = (N x (espejo d) (espejo i))"
value "espejo (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open> "N e (N g (H h) (H f)) (N c (H d) (H a))"\<close>

text \<open>
---------------------------------------------------------------------
Ejercicio 6. Demostrar que
preOrden (espejo a) = rev (postOrden a)
---------------------------------------------------------------------
\<close>

lemma "preOrden (espejo a) = rev (postOrden a)"
 by (induct a) auto

text \<open>
---------------------------------------------------------------------
Ejercicio 7. Demostrar que
postOrden (espejo a) = rev (preOrden a)
---------------------------------------------------------------------
\<close>
lemma "postOrden (espejo a) = rev (preOrden a)"
by (induct a) auto
text \<open>
---------------------------------------------------------------------
Ejercicio 8. Demostrar que
inOrden (espejo a) = rev (inOrden a)
---------------------------------------------------------------------
\<close>
theorem "inOrden (espejo a) = rev (inOrden a)"
by (induct a) auto
text \<open>
---------------------------------------------------------------------
Ejercicio 9. Definir la función
                raiz :: "'a arbol \<Rightarrow> 'a"
tal que (raiz a) es la raiz del árbol a. 
Por ejemplo,
raiz (N e (N c (H a) (H d)) (N g (H f) (H h))) = e
---------------------------------------------------------------------
\<close>
fun raiz :: "'a arbol \<Rightarrow> 'a" where
"raiz (H x) = x"
| "raiz (N x i d) = x"
value "raiz (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open>"= e"\<close>
text \<open>
---------------------------------------------------------------------
Ejercicio 10. Definir la función
             extremo_izquierda :: "'a arbol \<Rightarrow> 'a"
tal que (extremo_izquierda a) es el nodo más a la izquierda del árbol a.
Por ejemplo,
extremo_izquierda (N e (N c (H a) (H d)) (N g (H f) (H h))) = a
---------------------------------------------------------------------
\<close>
fun extremo_izquierda :: "'a arbol \<Rightarrow> 'a" where
"extremo_izquierda (H a) = a"
| "extremo_izquierda (N f x y) = (extremo_izquierda x)"
value "extremo_izquierda (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open>"= a"\<close>
text \<open>
---------------------------------------------------------------------
Ejercicio 11. Definir la función
                  extremo_derecha :: "'a arbol \<Rightarrow> 'a"
tal que (extremo_derecha a) es el nodo más a la derecha del árbol
a. 
Por ejemplo,
extremo_derecha (N e (N c (H a) (H d)) (N g (H f) (H h))) = h
---------------------------------------------------------------------
\<close>
fun extremo_derecha :: "'a arbol \<Rightarrow> 'a" where
"extremo_derecha (H x) = x"
| "extremo_derecha (N x i d) = (extremo_derecha d)"
value "extremo_derecha (N e (N c (H a) (H d)) (N g (H f) (H h)))"
text \<open>"= h"\<close>
text \<open>
---------------------------------------------------------------------
Ejercicio 12. Demostrar o refutar
last (inOrden a) = extremo_derecha a
---------------------------------------------------------------------
\<close>
lemma in_orden_novacio: "inOrden a \<noteq> []"
  by (induct a) auto

theorem "last (inOrden a) = extremo_derecha a"
proof(induct a)
  fix x:: 'a 
  show "last (inOrden (H x)) = extremo_derecha (H x)" by auto
next
  fix  x1a:: 'a
  fix  a1::"'a arbol"
  fix  a2::"'a arbol"
  assume h1: "last (inOrden a1) = extremo_derecha a1" and h2:"last (inOrden a2) = (extremo_derecha a2)"
  show "(last (inOrden (N x1a a1 a2))) = (extremo_derecha (N x1a a1 a2))"
  proof-
    have "(last (inOrden (N x1a a1 a2))) = last ((inOrden a1)@[x1a]@(inOrden a2))" by simp
    also have  "... = last ([x1a]@(inOrden a2))" by simp
    also have  "... = last (inOrden a2)" using in_orden_novacio  by auto
    also have  "... = (extremo_derecha a2)" using h2  by auto
    also have  "... = (extremo_derecha (N x1a a1 a2))" by auto
    finally 
    show "(last (inOrden (N x1a a1 a2))) = (extremo_derecha (N x1a a1 a2))" by simp
  qed
qed

lemma[simp]: "inOrden a \<noteq> []"
  by (induct a) auto

theorem "last (inOrden a) = extremo_derecha a"
by (induct a) auto
text \<open>
---------------------------------------------------------------------
Ejercicio 13. Demostrar o refutar
hd (inOrden a) = extremo_izquierda a
---------------------------------------------------------------------
\<close>
theorem "hd (inOrden a) = extremo_izquierda a"
by (induct a) auto
text \<open>
---------------------------------------------------------------------
Ejercicio 14. Demostrar o refutar
hd (preOrden a) = last (postOrden a)
---------------------------------------------------------------------
\<close>
theorem "hd (preOrden a) = last (postOrden a)"
by (induct a) auto

text \<open>
---------------------------------------------------------------------
Ejercicio 15. Demostrar o refutar
hd (preOrden a) = raiz a
---------------------------------------------------------------------
\<close>
theorem "hd (preOrden a) = raiz a"
by (induct a) auto
text \<open>
---------------------------------------------------------------------
Ejercicio 16. Demostrar o refutar
hd (inOrden a) = raiz a
---------------------------------------------------------------------
\<close>
theorem "hd (inOrden a) = raiz a"
quickcheck
oops

text \<open>
---------------------------------------------------------------------
Ejercicio 17. Demostrar o refutar
last (postOrden a) = raiz a
---------------------------------------------------------------------
\<close>
theorem "last (postOrden a) = raiz a"
by (induct a) auto

fun num_elementos:: "'a arbol \<Rightarrow> nat" where
"num_elementos (H a) = 1" |
"num_elementos (N x i d) = 1 + (num_elementos i) +  (num_elementos d)"

value "num_elementos(N e (N c (H a) (H d)) (N g (H f) (H h)))"

fun positivos::  "nat arbol \<Rightarrow> nat" where
"positivos (H a) = (if a > 0 then 1 else 0)" |
"positivos (N x i d) = (if x > 0 then 1 +  (positivos i) +  (positivos d) else  (positivos i) +  (positivos d)) "

value "positivos  (N (0::nat) (N 1 (H 0) (H 2)) (N 1 (H 0) (H 1)))"
end
