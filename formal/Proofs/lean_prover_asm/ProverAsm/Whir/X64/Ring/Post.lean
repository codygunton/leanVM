module

public import ProverAsm.Whir.X64.Ring.Dirty

/-!
# The ring switch at its stop

At the stop (`cZ`, `PZ`) the cut's facts and its frame give `RingPost` (`cZ_post`):

- the memory changed only in `cZ`'s dirty ranges (`Ring.Dirty`'s `dirtyZ`), the weights (the heap part) and the
  outer memory;
- the states' `Vec`, its buffer and the point's copy are the cut's words, the buffers handed out along the
  fragment (`FreshF.fresh`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Bus.X64.LayoutTables (known_usize)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (duplexStack DuplexSpec)

set_option Elab.async false

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

omit [Host] in
theorem len_lt63 {n : Nat} (h : 24 * n < 2 ^ 64) : n < 2 ^ 63 := by omega

omit [Host] in
theorem len_toNat {n : Nat} (h : 24 * n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

omit [Host] in
theorem len_pos8 {n : Nat} (h : 0 < n) : 2 ^ 3 ≤ 24 * n := by omega

omit [Host] in
/-- `n` bytes `o` into a range of `m` that does not wrap. -/
theorem noWrap_in {x : BitVec 64} {o n m : Nat} (h : x.toNat + m ≤ 2 ^ 64) (hn : 0 < n) (hle : o + n ≤ m) :
    NoWrap (x + BitVec.ofNat 64 o) n := by
  unfold NoWrap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- Word `i` of the stop's cut. -/
theorem wZ (i : Nat) {w : Write} (h : cZ.words[i]? = some w) : w ∈ cZ.words := List.mem_of_getElem? h

omit [Host] in
/-- `RingPost` with the runtime's state `σ'` after the fragment, and the two blocks apart. -/
@[expose] def RingPostAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (loc : RingLoc) (sponge : Sponge) (point sHat : List E) (m m' : MachineData) : Prop :=
  let ch := (sampledN sponge 16).1
  ∃ sp pp cap pcap, (0 < pcap → Apart sp (proveStateBytes * cap) pp (24 * pcap)) ∧ rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧ m'.df = false ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧ GotSlots σ' m'.dmem ∧ KeepsLive σ σ' ∧
    KeptOff σ.own m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone ∨
      InRegions [(loc.ps m, Statement.Transcript.stateSize), (loc.states m, 24), (loc.weights m, coordinateWeightsBytes)] p ∨ InRegions (loc.frame m) p) ∧
    Statement.Transcript.X64.StateAt m'.dmem (loc.ps m) (sampledN sponge 16).2 ∧ VecAt m'.dmem (loc.states m) sp 1 ∧ UsizeAt m'.dmem (loc.states m) cap ∧
    Fresh S σ σ' m m' sp (proveStateBytes * cap) ∧ VecEAt m'.dmem sp pp point ∧ UsizeAt m'.dmem sp pcap ∧ (0 < pcap → Fresh S σ σ' m m' pp (24 * pcap)) ∧
    EsAt m'.dmem (off sp 24) sHat ∧ EsAt m'.dmem (loc.weights m) (coordinateWeights ch)

/-- **The stop's facts are `RingPost`** with the runtime's state, which only took blocks. -/
theorem cZ_post (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cZ (PZ rt σ0 sc m0 sHat point sponge) g st (rtRel σ0.own)) :
    ∃ σ', Grown σ0 m0 σ' ∧ (∀ a, σ'.own a → σ0.own a ∨ Unm m0 a) ∧ RingPostAt rt S σ0 σ' openRingLoc sponge point sHat m0 st.data := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hlen : sHat.length = 64 := h.2.2.2.2.2.2.2.2.1
  have hRt := h.1
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨⟨⟨⟨⟨⟨hdf, hbase, h0, hal, σ1, hgr, hrt, hfresh, hxs⟩, -⟩, hcp⟩, hst⟩, hfs, -⟩, hWt, h160⟩ := hA.p
  obtain ⟨-, hp23, hp24⟩ := point_ghosts h hbase
  set E := cZ.envAt k g st.data
  have e0 : E.regions[0]? = some (g 17, 5256) := rfl
  have e5 : E.regions[5]? = some (g 26, 1560) := rfl
  -- the words of the states' `Vec` at `232(%rsp)` and of its point's `Vec` at the buffer
  have kw0 : ∀ (o : Nat) (v : Sym), (⟨0, o + 8, 8, v⟩ : Write) ∈ cZ.words → o + 16 ≤ 5256 →
      UsizeAt st.data.dmem (off (rspOf m0) o) (v.eval E).toNat := fun o v hw hn => by
    have := known_usize hA hA.m hw e0 (by rw [Nat.add_assoc]; exact hn) fun _ _ => rfl
    rwa [h17, fragBase_add m0 (Nat.le_add_left 8 o), Nat.add_sub_cancel] at this
  have kw5 : ∀ (o : Nat) (v : Sym), (⟨5, o, 8, v⟩ : Write) ∈ cZ.words → o + 8 ≤ 1560 →
      UsizeAt st.data.dmem (g 26 + BitVec.ofNat 64 o) (v.eval E).toNat := fun o v hw hn =>
    known_usize hA hA.m hw e5 hn fun _ _ => rfl
  have hoff2 : ∀ o j, off (off (rspOf m0) o) j = off (rspOf m0) (o + j) := fun o j => by
    simp only [off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlenN : (BitVec.ofNat 64 point.length).toNat = point.length := len_toNat hp24
  have u23 : ∀ o, (⟨5, o, 8, .var 23⟩ : Write) ∈ cZ.words → o + 8 ≤ 1560 →
      UsizeAt st.data.dmem (g 26 + BitVec.ofNat 64 o) point.length := fun o hw hn => by
    have := kw5 o (.var 23) hw hn
    rwa [show (Sym.var 23).eval E = g 23 from rfl, hp23, hlenN] at this
  have hp27 : g 27 ≠ 0 ∧ (g 27).toNat % 8 = 0 ∧ EsAt st.data.dmem (g 27) point := by
    rcases hcp with ⟨rfl, h8⟩ | ⟨hne0, hn0, hma, -, hes⟩
    · rw [h8]; exact ⟨by decide, by decide, by simp [EsAt, NoWrap, BytesAt]⟩
    · have := List.length_pos_iff.mpr hne0
      exact ⟨hn0, hma 3 (by decide) (len_pos8 this), hes⟩
  have hsfr : Fresh S σ0 σ1 m0 st.data (g 26) 1560 := FreshF.fresh hRt hfresh hrt.2.1
  have hnw26 : (g 26).toNat + 1560 ≤ 2 ^ 64 := hfresh.2.2.2.1
  refine ⟨σ1, hgr, hrt.2.2.2.1, g 26, g 27, 1, point.length, fun hpos => ?_, ?_, fun _ h => absurd h List.not_mem_nil, hdf, hrt.1, hrt.2.1,
    hrt.2.2.1, fun b hb => hrt.2.2.2.2 b hb (by simp [Scratches.blocks]), hA.kept.off, ?_, hfs, ?_, ?_, hsfr,
    ⟨⟨point.length, ?_, ?_, ?_, le_rfl, len_lt63 hp24, hp27.1, hp27.2.1⟩, hp27.2.2⟩, ?_, fun hpos => ?_, ?_, ?_⟩
  · -- the two blocks
    rcases hcp with ⟨rfl, -⟩ | ⟨-, -, -, hap, -⟩
    · exact absurd hpos (by simp)
    · exact hap
  · -- RSP
    have := hA.m.regs .rsp (.ptr 0 8) rfl
    simp only [Sym.eval] at this
    rw [Env.base_eq e0, h17] at this
    exact this.trans (BitVec.sub_add_cancel _ _)
  · -- the memory
    refine hA.frame.mono fun a ha => ?_
    rcases ha with hl | hw | ho | hu
    · rcases dirtyZ h hS hA hbase.2.2.2.1 h160 hl with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr (.inl h1)))
      · exact .inr (.inr (.inr (.inr h1)))
    · exact .inr (.inr (.inr (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hw⟩)))
    · exact ho.1.elim .inl fun h => .inr (.inl h)
    · exact .inr (.inr (.inl hu))
  · -- the states' `Vec`: capacity and length `1`, the buffer
    refine ⟨1, kw0 232 (.lit 1) (wZ 10 rfl) (by decide), ?_, ?_, le_rfl, by decide, h0, ?_⟩
    · have := kw0 240 (.ptr 5 0) (wZ 11 rfl) (by decide)
      rw [show (Sym.ptr 5 0).eval E = g 26 by
        show E.base 5 + BitVec.ofInt 64 0 = _; rw [Env.base_eq e5]; simp] at this
      rw [show openRingLoc.states m0 = off (rspOf m0) 232 from rfl, hoff2]
      exact this
    · rw [show openRingLoc.states m0 = off (rspOf m0) 232 from rfl, hoff2]
      exact kw0 248 (.lit 1) (wZ 12 rfl) (by decide)
    · have := hal 3 (by decide) (by decide); simpa using this
  · exact kw0 232 (.lit 1) (wZ 10 rfl) (by decide)
  · have := u23 0 (wZ 13 rfl) (by decide); rwa [BitVec.add_zero] at this
  · have := kw5 8 (.var 27) (wZ 14 rfl) (by decide); exact this
  · exact u23 16 (wZ 15 rfl) (by decide)
  · have := u23 0 (wZ 13 rfl) (by decide); rwa [BitVec.add_zero] at this
  · -- the point's copy, handed out along the fragment
    have hne : point ≠ [] := fun he => by simp [he] at hpos
    have hx : (g 27, 24 * point.length) ∈ copyB point.length g := by
      simp [copyB, List.length_pos_iff.mpr hne |>.ne']
      exact hp27.1
    exact FreshF.fresh hRt (hxs _ hx) hrt.2.1
  · -- the slices, `24` bytes into the buffer
    refine ⟨?_, hst⟩
    rw [hlen]
    exact noWrap_in hnw26 (by decide) (by decide)
  · -- the weights
    have hcl : (coordinateWeights (ch16 sponge)).length = 192 := by simp [coordinateWeights]
    refine ⟨?_, bytesAt_scalars _ _ fun j hj => ?_⟩
    · rw [hcl]
      exact noWrap_in hRnw (by decide) (by decide)
    have hj' : j < 192 := hcl ▸ hj
    have := (hWt j hj').2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at this
    show BytesAt _ (off (off (rspOf m0) 5248) (24 * j)) _
    rw [hoff2]
    exact this

end

end ProverAsm.Whir.X64.Ring
