module

public import ProverX64V3Clmul.Whir.Project.Body.Stage

/-!
# The closure of `Terms::project`: the numbers of a task

`Tk.nums`: the numbers that the code computes do not wrap, from the shape of the job's data and from where it lies.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

theorem flat_length {α : Type} (f : α → List UInt8) (n : Nat) (h : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem K8 (a : K) : a.toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
theorem E24 (a : E) : a.toBytes.length = 24 := by simp [E.toBytes, K8]

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64}

/-- Read-only data is not all of the address space: the stack is no part of it. -/
theorem Ok.short (hx : Ok x) {p : BitVec 64} {n : Nat} (hw : NoWrap p n) (h : ∀ q, InRange p n q → x.Rd q) : n < 2 ^ 64 := by
  have hr := hx.rsp
  refine Nat.lt_of_not_le fun hn ↦ ?_
  have hlt := (rspOf x.m0).isLt
  refine (hx.rd (rspOf x.m0) (h _ ?_)).2 (hx.sub _ ((hx.scrR _).2 ⟨by omega, by omega⟩))
  rw [inRange_iff hw]
  unfold NoWrap at hw
  omega

/-- **The numbers of the task.** -/
theorem Tk.nums (T : Tk x k kf ka kd y t o) : Nums y t := by
  obtain ⟨nL, h⟩ := T.sh
  have hpow : 2 ^ y.T.laneVars = 1024 * nB y := by
    show _ = 2 ^ 10 * 2 ^ (y.T.laneVars - y.T.lowVars)
    rw [h.low, ← Nat.pow_add]; congr 1; have := h.lane.1; omega
  have hB : 0 < nB y := Nat.two_pow_pos _
  have hst := h.stack
  have hnR := h.cuts.1
  have ht := T.ht
  rw [h.tasks] at ht
  have hln : ln y t < nL := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hl1 : (ln y t + 1) * 2 ^ y.T.laneVars ≤ nL * 2 ^ y.T.laneVars := Nat.mul_le_mul_right _ hln
  rw [Nat.add_mul, Nat.one_mul] at hl1
  have hcut : (y.nR - 1) * y.per < nB y := h.cuts.2
  have hnRl : y.nR ≤ nB y := by
    have : (y.nR - 1) * 1 ≤ (y.nR - 1) * y.per := Nat.mul_le_mul_left _ h.per.1
    omega
  have hm : t % y.nR < y.nR := Nat.mod_lt _ hnR
  have hlo : lo y t = t % y.nR * y.per := rfl
  have hlo' : t % y.nR * y.per ≤ (y.nR - 1) * y.per := Nat.mul_le_mul_right _ (by omega)
  have hhi : hi y t = min ((t % y.nR + 1) * y.per) (nB y) := rfl
  have hs1 : (t % y.nR + 1) * y.per = t % y.nR * y.per + y.per := Nat.succ_mul _ _
  have hp := h.per.1
  have hlb : ∀ b ∈ y.blks, b.2.length < 2 ^ 64 := fun b hb ↦ by
    have hb' : b ∈ y.regs := List.mem_append_left _ hb
    exact Ok.short T.ok (T.inm.regs b hb').1 fun q hq ↦ T.rd q (.inr ⟨b, hb', hq⟩)
  have h1 := hlb (y.sp, y.stack.toList.flatMap K.toBytes) (by simp [Project.Lay.blks])
  have h2 := hlb (y.gp, y.T.gamma.toList.flatMap E.toBytes) (by simp [Project.Lay.blks])
  have h3 := hlb (y.repp, Lay.bools y.T.repeats.toList) (by simp [Project.Lay.blks])
  rw [flat_length _ 8 K8, Array.length_toList] at h1
  rw [flat_length _ 24 E24, Array.length_toList] at h2
  simp only [Lay.bools, List.length_map, Array.length_toList] at h3
  have hnL : nL * y.nR ≤ nL * 2 ^ y.T.laneVars := Nat.mul_le_mul_left _ (by omega)
  refine ⟨hpow, by omega, ?_, by rw [hlo, Nat.mul_comm], hhi, by omega, by omega, h.pats, hnR, hm, hnRl, h.small.1, h.small.2, ?_, h3, by omega, by omega, h.lane.2, h.per, h.ring.2.2⟩
  · unfold w0; omega
  · show _ + 192 * _ = _; rw [h.rings]

end

end ProverX64V3Clmul.Whir.Project.Body
