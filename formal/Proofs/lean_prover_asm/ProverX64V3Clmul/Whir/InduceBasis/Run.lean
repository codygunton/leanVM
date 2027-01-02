module

public import ProverX64V3Clmul.Whir.InduceBasis.Sum
public import ProverX64V3Clmul.Whir.FnDisp.Alone

/-!
# `induce_basis`' outputs: the trampoline meets its contract

- `outs`: the outputs of a chunk. `turn`: one chunk. `induceBasis_run`: `InduceBasisRun`.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Closure1Closure0Closure02
open ProverAsm.Model.Whir.Induce (Weights8)

public section

variable {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {G m lo t : Nat}

section
variable [Host] {c : Claim} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {st : MachineState} {dT : DataMem} {a : Nat}
  {tr : MachineState → (MachineState → Prop) → Prop}
  (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx A packed low G m lo c m0 S).Rd (Cx A packed low G m lo c m0 S).Wr Host.exe s P → tr s P)
  (h : Ok L.F (Cx A packed low G m lo c m0 S)) (hN : Nums A packed low G m lo) (hC : ConOk (Cx A packed low G m lo c m0 S) L (Gj A packed low G m lo))
include hp hl h hN hC

/-- **The outputs of a chunk**, from output `d` on. -/
theorem outs (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64) : ∀ r d g st, d + r + 1 = 2 ^ lo →
    At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cO
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + d) (Rk A G lo t d)) g st →
    Eventually tr (fun st' ↦ ∃ g',
      (t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + 2 ^ lo) (Hk (t + 1))) g' st') ∨
      (t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cX
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + 2 ^ lo) fun _ ↦ True) g' st')) st := by
  have hG0 := hN.G0
  intro r
  induction r with
  | zero =>
    intro d g st hr hA
    refine Eventually.bindR (outStart hp hl h hN hC ht hst hsp (by omega) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine (output hp hl h hN hC ht hst hsp hsl (by omega) (G - 1) 0 g1 st1 (by omega) h1).monoR fun st2 ⟨g2, h2⟩ ↦ ⟨g2, ?_⟩
    rcases h2 with ⟨e, -⟩ | ⟨e, e', h2⟩ | ⟨e, e', h2⟩
    · omega
    · rw [e] at h2; exact .inl ⟨e', h2⟩
    · rw [e] at h2; exact .inr ⟨e', h2⟩
  | succ r ih =>
    intro d g st hr hA
    refine Eventually.bindR (outStart hp hl h hN hC ht hst hsp (by omega) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bindR (output hp hl h hN hC ht hst hsp hsl (by omega) (G - 1) 0 g1 st1 (by omega) h1) fun st2 ⟨g2, h2⟩ ↦ ?_
    rcases h2 with ⟨-, h2⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact ih (d + 1) g2 st2 (by omega) h2
    · omega
    · omega

/-- **One chunk.** -/
theorem turn (ht : t < 2 ^ (m - lo)) (hst : c.start ≤ t) (hsp : t < c.stop) (hsl : c.stop < 2 ^ 64)
    (hA : At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
      (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t) (Hk t)) g st) :
    Eventually tr (fun st' ↦ ∃ g',
      (t + 1 < c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cH
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + 2 ^ lo) (Hk (t + 1))) g' st') ∨
      (t + 1 = c.stop ∧ At2 k m0 L.F ((Cx A packed low G m lo c m0 S).Out L.F) noH cX
        (PB (Cx A packed low G m lo c m0 S) L.N (Gj A packed low G m lo) dT a (2 ^ lo * t + 2 ^ lo) fun _ ↦ True) g' st')) st := by
  have hD0 : 0 < 2 ^ lo := Nat.two_pow_pos _
  exact Eventually.bindR (row hp hl h hN hC ht hA) fun st1 ⟨g1, h1⟩ ↦
    outs hp hl h hN hC ht hst hsp hsl (2 ^ lo - 1) 0 g1 st1 (by omega) h1

end

/-- **The claim's loop.** -/
theorem loop [Host] {k : Nat} (hp : Placed code k) {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {G m lo : Nat} {c : Claim} {m0 : MachineData} {S : Nat} (h : Ok L.F (Cx A packed low G m lo c m0 S))
    {tr : MachineState → (MachineState → Prop) → Prop} (hl : ∀ s P, step1Acc (Cx A packed low G m lo c m0 S).Rd (Cx A packed low G m lo c m0 S).Wr Host.exe s P → tr s P) :
    Loop (Cx A packed low G m lo c m0 S) L k tr (Gj A packed low G m lo) cH cX (Hk) fun _ ↦ True := by
  have hN := nums h.inv
  have hC := conOk (c := c) (m0 := m0) (S := S) h.inv
  have hD0 : 0 < 2 ^ lo := Nat.two_pow_pos _
  have hfits := hN.fits
  have hcnt : (2 ^ m + 2 ^ lo - 1) / 2 ^ lo = 2 ^ (m - lo) := by
    rw [ceil_eq hD0, hN.pow, Nat.mul_div_cancel_left _ hD0, Nat.mul_mod_right]; rfl
  have hstop : c.stop ≤ 2 ^ (m - lo) := by rw [← hcnt]; exact h.le
  have hsl : c.stop < 2 ^ 64 := by
    have : 2 ^ (m - lo) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  refine ⟨enterAt hp hl h hC _ (ChunkJob.lo_le _), fun t g st hst ht hA ↦ ?_, fun g dT a b st hA ↦ ?_⟩
  · have ht' : t < 2 ^ (m - lo) := Nat.lt_of_lt_of_le (show t < c.stop from ht) hstop
    obtain ⟨-, l1, l2, -⟩ := lo_facts (J := induceBasisJob A packed low G m lo) (t := t) hD0
      (show t < (2 ^ m + 2 ^ lo - 1) / 2 ^ lo by rw [hcnt]; exact ht')
    have hch := (hN.chunk ht').1
    have l2 : (induceBasisJob A packed low G m lo).lo (t + 1) = 2 ^ lo * t + 2 ^ lo := by
      rw [l2]; show 2 ^ lo * t + min (2 ^ m - 2 ^ lo * t) (2 ^ lo) = _; omega
    have l1 : (induceBasisJob A packed low G m lo).lo t = 2 ^ lo * t := l1
    have hA' := hA
    rw [l1] at hA' ⊢
    rw [l2]
    exact turn hp hl h hN hC ht' hst ht hsl hA'
  · refine walkAt hp hl h hC sX hA (by simp) (by simp) wX (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · unfold okX at hk; split at hk
      · rename_i a hs; exact .inr ⟨a, hs⟩
      · cases hk
    unfold okX at hk
    split at hk
    · rename_i a hs
      rw [hs] at hpc
      exact .done _ (leave hA hm hpc hk)
    · cases hk

/-- **`induce_basis`' outputs: the trampoline meets the family's contract.** -/
theorem induceBasis_run [Host] : InduceBasisRun := by
  intro k hp rt S T vt cell A packed low G m lo Stp hS
  have he : Kraken.label! induceBasisLabel = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact chunksRun_of (L := L) (induceBasis_ok A packed low G m lo) hS (fun d hd q hq ↦ induceBasis_mapped d hd q hq) fun c m0 h tr hl _ ↦ loop hp h hl

/-- **The trampoline called alone** makes all outputs. -/
theorem induceBasis_alone [Host] {k : Nat} (hp : Placed code k) {A : InduceBasisAt} {packed : Array Weights8} {low : Array K} {G m lo : Nat} {S : Nat} (hS : L.F ≤ S) (hn : 0 < (induceBasisJob A packed low G m lo).n) (hw : 0 < (induceBasisJob A packed low G m lo).w) :
    (induceBasisJob A packed low G m lo).Alone S (Kraken.label! induceBasisLabel) := by
  have he : Kraken.label! induceBasisLabel = Host.addrOf k := hp.label (j := 0) rfl
  rw [he]
  exact FnDisp.alone_of (L := L) (induceBasis_ok A packed low G m lo) hS (fun d hd q hq ↦ induceBasis_mapped d hd q hq) hn hw fun c m0 h tr hl ↦ loop hp h hl

#guard_axioms induceBasis_alone
#guard_axioms induceBasis_run

end

end ProverX64V3Clmul.Whir.InduceBasis
