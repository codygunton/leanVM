module

public import ProverAsm.Whir.Open.RingTerms.Factors
public import ProverAsm.Whir.Open.RingTerms.Table
import all ProverAsm.Whir.Open.RingTerms.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The table of the ring's low factors (x86-64)

`low_table`: from directive 3278 to 3287, the table of the first ten factors is in a block of its own (`AtLow`), or the run ends at a refused allocation.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverAsm.Whir.Open.Claims (go_reg go_word facs_same)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- The ring's low factors, and their table: the weights of its `BitFold`. -/
def ringLow (a : OpenArgs) : List Factor := (ringFacs a).take 10
def lowWeights (a : OpenArgs) : Array E := extendTable #[] (ringLow a)

/-- **Directive 3287**: the factors are in the block `b`, the table of the low ones at `tp`, with room for `cap`. -/
structure AtLow [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cap), (b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList ((640, cap) :: (648, tp.toNat) :: (656, 1024) :: factorWords a e pt b) m
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  table : VecOfAt m.dmem (ofr m0 640) tp 24 8 (EAt m.dmem) (lowWeights a).toList
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length
  rbx : reg m .rbx = BitVec.ofNat 64 320

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b : BitVec 64}

theorem ringLow_length (h : 16 ≤ a.μ) : (ringLow a).length = 10 := by rw [ringLow, List.length_take, ringFacs_length]; omega

/-- **The low factors' table**, from directive 3278 to 3287. -/
theorem low_table (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b a.μ st.data)
    (hpc : st.pc = Host.addrOf (k + 3278)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3287) ∧ ∃ σ2 own2 tp cap, AtLow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp cap z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hlen := ringLow_length (a := a) b1
  have B := h.built
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hfs : ∀ j (hj : j < (ringLow a).length), FactorAt st.data.dmem (off b (0 + 32 * j)) (ringLow a)[j] := fun j hj ↦ by
    have := h.facs j (by rw [ringFacs_length]; omega) (by omega)
    rw [Nat.zero_add]
    simpa only [ringLow, List.getElem_take] using this
  let g := ghosts m0 openFrame [b]
  have hrs : rC.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yC hrs trivial .nil hpc rfl trivial ⟨word_in (n := 16) (B.word (o := 32) (v := b.toNat) List.mem_cons_self) rfl, word_in (n := 16) (B.word (o := 96) (v := 10) (List.mem_of_getElem? (i := 12) rfl)) rfl, trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 648, 672)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_table (calls := calls) (o := 640) (q := 0) (b := (b, 32 * a.μ)) (fs := ringLow a) (more' := factorWords a e pt b) E hx hSr (by omega) B hc (by decide +kernel) rfl (fun _ h ↦ h) List.mem_cons_self (by rw [hlen]; simp only; omega) hfs (by omega)
    (go_word hrs hl 640 (.lit 0) (n := 0) (by decide +kernel) rfl) (go_word hrs hl 648 (.lit 8) (n := 8) (by decide +kernel) rfl) (go_word hrs hl 656 (.lit 0) (n := 0) (by decide +kernel) rfl) hl.2.2.1
    (go_reg hl .rdi (.ptr 0 648) (by decide +kernel) (Blocks.ofr_ptr 640)) (go_reg hl .rsi (.var 18) (by decide +kernel) (off_zero b).symm) (by rw [hlen]; exact go_reg hl .rdx (.lit 10) (by decide +kernel) rfl) hz
    (fun r σ2 own2 tp cap hpc2 hsv hr2 hs2 _ h1 h2 hv B2 ↦ .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, own2, tp, cap, ?_⟩)) fun z hz ↦ .inl hz
  rw [hlen] at h1 B2
  refine ⟨B2, ⟨h1, h2⟩, hv, fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs2.held hbo (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl' (by rw [ringFacs_length] at hl'; exact hl')),
    (hsv .rbp rfl).trans (go_reg hl .rbp (.reg .rbp) (by decide +kernel) h.rbp), (hsv .rbx rfl).trans (go_reg hl .rbx (.reg .rbx) (by decide +kernel) h.rbx)⟩

end

#guard_axioms low_table

end ProverAsm.Whir.Open.RingTerms
