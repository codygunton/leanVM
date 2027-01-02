module

public import ProverAsm.Bus.X64.Sort.DriftB.Fn
public import ProverAsm.Bus.X64.Sort.Med3B.Fn
public import ProverAsm.Bus.X64.Sort.QsB.Fn
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `driftsort_main<&LeafBlock>`: its stack and the callees

`driftsort_main` calls `drift::sort` with 512 words of its own frame as the scratch. `mZ` is its context, with no scratch; `mY` the callee's, with those words as the scratch: the callee's stack ends below them.
`drift_at`: `drift::sort` and the functions that it calls, over `memcpy`'s contract.
-/

namespace ProverAsm.Bus.X64.Sort.MainB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.DriftB ProverAsm.Bus.X64.Sort.Med3B ProverAsm.Bus.X64.Sort.QsB

@[expose] public section

/-- **Where the areas are**: the slice of `n` words at `v`, `memcpy`'s GOT slot, the keys of `P`, off the stack of `S` bytes below the return address at `R`. -/
structure Place (S : Nat) (R v got : BitVec 64) (n : Nat) (P : List (BitVec 64)) : Prop where
  hS : S ≤ R.toNat
  hR : R.toNat + 8 ≤ 2 ^ 64
  al : R.toNat % 16 = 8
  hv : v.toNat + 8 * n < 2 ^ 64
  sv : v.toNat + 8 * n ≤ R.toNat - S ∨ R.toNat + 8 ≤ v.toNat
  hg : got.toNat + 8 ≤ 2 ^ 64
  sg : got.toNat + 8 ≤ R.toNat - S ∨ R.toNat + 8 ≤ got.toNat
  vg : Apart v (8 * n) got 8
  hk : ∀ p ∈ P, (p + BitVec.ofNat 64 32).toNat + 8 ≤ 2 ^ 64 ∧ ((p + BitVec.ofNat 64 32).toNat + 8 ≤ R.toNat - S ∨ R.toNat + 8 ≤ (p + BitVec.ofNat 64 32).toNat) ∧ Apart v (8 * n) (p + BitVec.ofNat 64 32) 8

/-- `driftsort_main`'s context. -/
def mZ (S : Nat) (R v got : BitVec 64) (n : Nat) : Ctx := Ctx.frame { v := v, N := n, b := 0#64, NB := 0, P := [], got := got, lo := R.toNat - S, hi := 0, fb := 0, F := 0 } R 4144 0 0 4152

/-- `drift::sort`'s context. -/
def mY (S : Nat) (R v got : BitVec 64) (n : Nat) (P : List (BitVec 64)) : Ctx := Ctx.frame { v := v, N := n, b := R - 4136#64, NB := 512, P := P, got := got, lo := R.toNat - S, hi := 0, fb := 0, F := 0 } (R - 4144#64) 0 0 0 8

/-- The functions below `driftsort_main`, placed on the host. -/
structure Callees [Host] : Prop where
  drift : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure04.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure05.code k
  sort8 : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k
  median : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure0.code k

end

public section

variable {S Sm Sd : Nat} {R v got : BitVec 64} {n : Nat} {P : List (BitVec 64)}

theorem sub_nat {x : BitVec 64} {c : Nat} (h : c ≤ x.toNat) : (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := x.isLt; omega

theorem mZ_ok (h : Place S R v got n P) (hS : 4144 ≤ S) : (mZ S R v got n).Ok := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, -⟩ := h
  have e : (R - BitVec.ofNat 64 4144).toNat = R.toNat - 4144 := sub_nat (by omega)
  refine { vw := Nat.le_of_lt h4, bw := by show NoWrap 0#64 (8 * 0); simp [NoWrap], vs := h4, bs := by show (0#64).toNat + 8 * 0 < _; simp, kw := nofun, aw := nofun, gw := h6, hw := h2, flo := ?_, fhi := ?_, h2F := Nat.zero_le _,
           vb := .inr ?_, vk := nofun, bk := nofun, va := nofun, ba := nofun, vg := h8, bg := .inl ?_, sv := h5, sb := .inl ?_, sk := nofun, sa := nofun, sg := h7 }
  · show R.toNat - S ≤ (R - BitVec.ofNat 64 4144).toNat; omega
  · show (R - BitVec.ofNat 64 4144).toNat + (4144 + 8) ≤ R.toNat + 8; omega
  · show (0#64).toNat + 8 * 0 ≤ _; simp
  · show (0#64).toNat + 8 * 0 ≤ _; simp
  · show (0#64).toNat + 8 * 0 ≤ _; simp

theorem mY_ok (h : Place S R v got n P) (hS : 4144 ≤ S) : (mY S R v got n P).Ok := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9⟩ := h
  have e : (R - 4144#64).toNat = R.toNat - 4144 := sub_nat (by omega)
  have e' : (R - 4144#64 - BitVec.ofNat 64 0).toNat = R.toNat - 4144 := by rw [show R - 4144#64 - BitVec.ofNat 64 0 = R - 4144#64 from BitVec.sub_zero _, e]
  have eb : (R - 4136#64).toNat = R.toNat - 4136 := sub_nat (by omega)
  have off : ∀ {a : BitVec 64} {c : Nat}, a.toNat + c ≤ R.toNat - S ∨ R.toNat + 8 ≤ a.toNat → (mY S R v got n P).Off a c := fun {a c} h ↦ by
    show a.toNat + c ≤ R.toNat - S ∨ (R - 4144#64).toNat + 8 ≤ a.toNat; omega
  have apb : ∀ {a : BitVec 64} {c : Nat}, a.toNat + c ≤ R.toNat - S ∨ R.toNat + 8 ≤ a.toNat → Apart (R - 4136#64) (8 * 512) a c := fun {a c} h ↦ by unfold Apart; omega
  refine { vw := Nat.le_of_lt h4, bw := ?_, vs := h4, bs := ?_, kw := fun p hp ↦ (h9 p hp).1, aw := nofun, gw := h6, hw := ?_, flo := ?_, fhi := ?_, h2F := Nat.zero_le _,
           vb := ?_, vk := fun p hp ↦ (h9 p hp).2.2, bk := fun p hp ↦ apb (h9 p hp).2.1, va := nofun, ba := nofun, vg := h8, bg := apb h7, sv := off h5, sb := ?_, sk := fun p hp ↦ off (h9 p hp).2.1, sa := nofun, sg := off h7 }
  · show (R - 4136#64).toNat + 8 * 512 ≤ _; omega
  · show (R - 4136#64).toNat + 8 * 512 < _; omega
  · show (R - 4144#64).toNat + 8 ≤ _; omega
  · show R.toNat - S ≤ (R - 4144#64 - BitVec.ofNat 64 0).toNat; omega
  · show (R - 4144#64 - BitVec.ofNat 64 0).toNat + (0 + 8) ≤ (R - 4144#64).toNat + 8; omega
  · show v.toNat + 8 * n ≤ (R - 4136#64).toNat ∨ (R - 4136#64).toNat + 8 * 512 ≤ v.toNat; omega
  · show (R - 4136#64).toNat + 8 * 512 ≤ R.toNat - S ∨ (R - 4144#64).toNat + 8 ≤ (R - 4136#64).toNat; omega

/-- The bytes that the callee may write, `driftsort_main` may. -/
theorem mY_sub (h : Place S R v got n P) (hS : 4144 ≤ S) {p : BitVec 64} (hp : (mY S R v got n P).W p) : (mZ S R v got n).W p := by
  obtain ⟨h1, h2, -⟩ := h
  have e : (R - 4144#64).toNat = R.toNat - 4144 := sub_nat (by omega)
  have eb : (R - 4136#64).toNat = R.toNat - 4136 := sub_nat (by omega)
  rcases hp with hp | hp | hp
  · exact .inl hp
  · have hp := (inRange_iff (show (R - 4136#64).toNat + 8 * 512 ≤ 2 ^ 64 by omega)).mp hp
    exact .inr (.inr ⟨by show R.toNat - S ≤ _; omega, by show _ < R.toNat + 8; omega⟩)
  · have h3 : R.toNat - S ≤ p.toNat := hp.1
    have h4 : p.toNat < (R - 4144#64).toNat + 8 := hp.2
    exact .inr (.inr ⟨h3, by show _ < R.toNat + 8; omega⟩)

variable [Host] {rt : Runtime}

/-- `memcpy`'s contract with more stack. -/
theorem memcpy_up {S' : Nat} (h : MemcpySpec rt S) (hS : S ≤ S') : MemcpySpec rt S' := fun m ⟨h1, h2, h3⟩ ↦
  (h m ⟨h1, StackOk.down h2 hS, h3.mono fun _ hp ↦ hp.imp id fun hp ↦ scratch_mono h2 hS hp⟩).mono fun _ ⟨e1, e2, e3, e4⟩ ↦ ⟨e1, e2, UpToScratch.up h2 hS e3, e4⟩

/-- **`drift::sort` sorts**, in both modes. -/
theorem drift_at (c : Callees) (hcp : MemcpySpec rt Sm) (hS : Sm + 3368 ≤ Sd) (E : Bool) : DrAt rt Sd E := by
  obtain ⟨⟨kd, hd⟩, ⟨kq, hq⟩, ⟨k8, h8⟩, ⟨km, hm⟩⟩ := c
  have small : ∀ S, Sm + 168 ≤ S → QsAt rt S 32 0 := fun S h ↦ qs_small hq h8 (by omega)
  have eager : ∀ S, Sm + 952 ≤ S → DrAt rt S true := fun S h Y A K lo n st Q h1 h2 h3 h4 ↦
    drift_fn (Sc := Sm + 168) hd (memcpy_up hcp (by omega)) (small _ (Nat.le_refl _)) (fun h ↦ absurd h (by decide)) (by omega) h1 h2 h3 h4
  have quick : QsAt rt (Sm + 2584) 256 16 :=
    qs_fn (Sb := Sm + 952) hq h8 (fun S h ↦ memcpy_up hcp (by omega)) (fun S h ↦ med_fn hm 1 S (by omega) (by decide)) eager (by omega) 16 (Nat.le_refl _)
  exact fun Y A K lo n st Q h1 h2 h3 h4 ↦ drift_fn (Sc := Sm + 2584) hd (memcpy_up hcp (by omega)) (small _ (by omega)) (fun _ ↦ quick) (by omega) h1 h2 h3 h4

end

#guard_axioms drift_at

end ProverAsm.Bus.X64.Sort.MainB
