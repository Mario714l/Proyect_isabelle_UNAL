theory propio_soluciones
  imports Main
begin

fun potencia :: "nat ⇒ nat ⇒ nat" where
  "potencia x 0 = 1" |
  "potencia x (Suc n) = x * potencia x n"

lemma ejercicio_1: "potencia x 0 = 1"
  by simp

lemma ejercicio_2: "potencia x 1 = x"
  by simp

lemma ejercicio_3: "potencia 1 n = 1"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by simp
qed

lemma ejercicio_4: "potencia x (m + n) = potencia x m * potencia x n"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  then show ?case by simp
qed

lemma ejercicio_5: "potencia (x * y) n = potencia x n * potencia y n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp add: algebra_simps)
qed

end