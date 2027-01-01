module

public import ProverAsm.Bus.X64.Products.Chunks.Confined
public import ProverAsm.Bus.X64.Products.TrampKit
public import ProverAsm.Runtime.X64.Restrict
import ProverAsm.Heavy

/-!
# A `for_each_chunks_mut` job's claims, confined

`ChunksRunIn.of_claim`: a trampoline whose claims meet their contract under every bound on their writes (`ChunkPre`, `ChunkPost`) meets `ChunksRunIn`: the claim
runs on the memory that holds its own bytes alone (`confine`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.X64 ProverX64V3Clmul.Pool
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

@[expose] public section

/-- **A claim's entry**, with the job's words, constants and inputs in memory and the claim's chunks alone of the destination. -/
structure ChunkPre [Kraken.Labels] (S : Nat) (y : ChunksView) (P : DataMem → Prop) (inputs : BitVec 64 → Prop) (c : Claim) (m : MachineData) : Prop where
  rdi : reg m .rdi = y.data
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  st : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  J : ∀ p, scratchRet m S p → ¬ y.Bytes inputs p
  df : m.df = false
  inv : y.InvAt c m.dmem
  ro : RodataIn m.dmem
  reads : Reads inputs P m.dmem
  ap : ∀ q, inputs q ∨ RodataBytes q → ¬ y.Dst q
  got : ∀ l ∈ ["memcpy", "memset"], WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  gotSep : ["memcpy", "memset"].Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8
  gotOff : ∀ q, scratchRet m S q ∨ y.Bytes inputs q → GotApart q 1

/-- **A claim's return**: its tasks done, but on its stack. -/
def ChunkPost (S : Nat) (y : ChunksView) (vals : Nat → List E) (c : Claim) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ y.Done vals m.dmem c (scratch m S) c.stop st.data.dmem ∧ Saved m st.data ∧ st.data.df = false

end

public section

variable [Host] {rt : Runtime} {S : Nat} {cell vt : BitVec 64} {i : Fin 6} {y : ChunksView} {P : DataMem → Prop} {inputs : BitVec 64 → Prop}
  {vals : Nat → List E}

/-- **The claims, confined.** -/
theorem ChunksRunIn.of_claim (hF : y.Fits vals)
    (h : ∀ Wr c m, c.start < c.stop → c.stop ≤ y.tasks → ChW (.claim rt Wr) S y c m → ChunkPre S y P inputs c m →
      Eventually (WConf.claim rt Wr).tr (ChunkPost S y vals c m) ⟨m, Kraken.label! (trampoline i)⟩) :
    ChunksRunIn rt S cell i y vt P inputs vals := by
  rintro hgo T stop c hc m ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨⟨hws, hdm, hdnw, hpos, hw0, hv0⟩, hro, hreads, hap⟩, -, hdf⟩ hgs
  let A : BitVec 64 → Prop := fun q ↦ y.Rd inputs q ∨ y.W c q ∨ scratchRet m S q
  have hRA : ∀ q, y.Rd inputs q → A q := fun _ ↦ .inl
  have hWA : ∀ q, y.W c q → A q := fun _ h ↦ .inr (.inl h)
  have hSA : ∀ q, scratchRet m S q → A q := fun _ h ↦ .inr (.inr h)
  obtain ⟨g, hg, hgd⟩ := exists_restrict A m.dmem
  let mr : MachineData := { m with dmem := g }
  have hlt : ∀ {a : BitVec 64} {n i : Nat}, n ≤ 2 ^ 64 → i < n → InRange a n (a + BitVec.ofNat 64 i) := fun hn hi ↦ by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  have hSn : S + 8 ≤ 2 ^ 64 := by have := hst.1; have := hst.2.1; omega
  have hretA : ∀ i < 8, scratchRet m S (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [e]
    exact hlt hSn (by omega)
  have hretr : retOf mr = retOf m := by
    unfold retOf
    rw [show rspOf mr = rspOf m from rfl, loadInt_on (d₁ := m.dmem) (d₂ := g) fun i hi ↦ hg _ (hSA _ (hretA i hi))]
  have hgot : ∀ l ∈ ["memcpy", "memset"], ∀ i < 8, A (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦ .inl (.inr (.inr (.inr ⟨l, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    tauto, hlt (by decide) hi⟩)))
  have hpre : ChunkPre S y P inputs c mr :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, al := hal, J := hJ, df := hdf, ap := hap
      st := ⟨hst.1, hst.2.1, fun i hi ↦ by
        show (g.get? (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i)).isSome
        rw [hg _ (hSA _ (hlt hSn hi))]
        exact hst.2.2 i hi⟩
      inv := ⟨fun w hw ↦ ⟨(hws w hw).1.of_agree fun i hi ↦ hg _ (hRA _ (.inl ⟨w, hw, hlt (by decide) hi⟩)), (hws w hw).2⟩, fun q hq ↦ by
        show (g.get? q).isSome
        rw [hg q (hWA q hq)]
        exact ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hdm (ChunksView.W_dst hq), hdnw, hpos, hw0, hv0⟩
      ro := fun t ht ↦ by
        obtain ⟨h1, h2, h3⟩ := hro t ht
        refine ⟨fun i hi ↦ ?_, h2, h3⟩
        show g.get? _ = _
        rw [hg _ (hRA _ (.inr (.inl ⟨_, List.mem_map_of_mem ht, hlt (by unfold NoWrap at h2; omega) hi⟩)))]
        exact h1 i hi
      reads := fun d hd ↦ hreads d fun p hp ↦ (hd p hp).trans (hg p (hRA p (.inr (.inr (.inl hp)))))
      got := fun l hl ↦ by
        obtain ⟨h1, h2⟩ := hgs.1 l ((show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl)
        exact ⟨h1.of_agree fun i hi ↦ hg _ (hgot l hl i hi), h2⟩
      gotSep := hgo.1.sublist (by decide)
      gotOff := fun q hq ↦ hq.elim (hgs.2 q) (hgo.2 q) }
  refine (confine (Rd := A) (Wr := fun q ↦ y.W c q ∨ scratchRet m S q) (g := g) hg hgd
    (h _ c mr hc.1 hc.2.1 ⟨fun _ h ↦ .inr h, fun _ h ↦ .inl h⟩ hpre)).monoR
    fun st ⟨g', hq, hr, hso, hk⟩ ↦ ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  refine .inl ⟨h1.trans hretr, h2, fun q hq ↦ ?_, ⟨h4.1, hk⟩, h5⟩
  have hD : ∀ q, ¬ scratch m S q → g'.get? q = (y.eff vals c g).get? q := h3.1
  by_cases hw : y.W c q
  · rw [hr q (hWA q hw), hD q hq]
    exact ChunksView.get?_eff_in hF hdnw c g m.dmem hw
  · rw [ChunksView.get?_eff_out hF hdnw c m.dmem hw]
    by_cases hs : scratchRet m S q
    · rw [hr q (hSA q hs), hD q hq, ChunksView.get?_eff_out hF hdnw c g hw]
      exact hg q (hSA q hs)
    · exact hso q (not_or.mpr ⟨hw, hs⟩)

#guard_axioms ChunksRunIn.of_claim

end

end ProverAsm.Bus.X64.Products
