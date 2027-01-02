module

public import ProverAsm.Whir.Open.Calls.Grow
public import ProverX64V3Clmul.Whir.ExtendTable.Contract
import ProverAsm.Commit.X64.Absorb.Leaves
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A call of `extend_table`

`extend_step`: `extend_table` called from the body, for a `Vec` in the frame or in a held block, and factors in a held block. It returns with the table of the factors after the elements, or the process
ends at a refused allocation.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.TranscriptTier (LiveSwap Moved VecHdr)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Whir (allocEnds_ok)
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec ExtendPre ExtendPost)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open ProverAsm.Model.Whir.StackOpen (Factor extendTable)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section

theorem off_off' (x : BitVec 64) (i j : Nat) : off (off x i) j = off x (i + j) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of elements that are each in place. -/
theorem esBytes_of {d : DataMem} : ∀ {a : BitVec 64} {xs : List E}, (∀ i (hi : i < xs.length), EAt d (off a (24 * i)) xs[i]) → BytesAt d a (xs.flatMap E.toBytes)
  | _, [], _ => fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  | a, x :: xs, h => fun i hi ↦ by
    have hx : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
    have h0 : EAt d (off a (24 * 0)) x := h 0 (Nat.zero_lt_succ _)
    rw [Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have ih := esBytes_of (d := d) (a := off a 24) (xs := xs) fun j hj ↦ by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rw [off_off']
      rwa [Nat.mul_succ, Nat.add_comm] at this
    simp only [List.flatMap_cons, List.length_append, hx] at hi
    simp only [List.flatMap_cons, List.getElem_append, hx]
    split
    · rename_i hl
      exact h0 i (by omega)
    · rename_i hl
      have := ih (i - 24) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega] at this
      exact this

/-- An element from the bytes of all. -/
theorem esBytes_get {d : DataMem} {a : BitVec 64} {xs : List E} (h : BytesAt d a (xs.flatMap E.toBytes)) {i : Nat} (hi : i < xs.length) : EAt d (off a (24 * i)) xs[i] := by
  have e : xs.flatMap E.toBytes = (List.range xs.length).flatMap fun j ↦ (xs.getD j 0).toBytes := by
    have : xs = (List.range xs.length).map fun j ↦ xs.getD j 0 := List.ext_getElem (by simp) fun j h1 h2 ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    conv_lhs => rw [this, List.flatMap_map]
  rw [e] at h
  have := ProverAsm.Commit.X64.Absorb.bytesAt_flatMap_range (w := 24) (fun j ↦ NativeProver.Transcript.length_toBytes _) h hi
  rwa [show xs.getD i 0 = xs[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]] at this

theorem apart_sub {a b : BitVec 64} {n k o j : Nat} (h : Apart a n b k) (hj : o + j ≤ k) (hw : b.toNat + k < 2 ^ 64) : Apart a n (off b o) j := by
  have e : (off b o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart at h ⊢
  omega

theorem apart_sub_left {a b : BitVec 64} {n k o j : Nat} (h : Apart b k a n) (hj : o + j ≤ k) (hw : b.toNat + k < 2 ^ 64) : Apart (off b o) j a n := (apart_sub h.symm hj hw).symm

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n ke : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A part of a region** in the place of the region, before read-only data. The list `ts` is a variable here: for the function's own tables the kernel would evaluate them. -/
theorem regions_sub {ρ : RtState} {m : MachineData} {s : Nat} {v : BitVec 64} {b : BitVec 64 × Nat} {l ts : List (BitVec 64 × Nat)} {o k w : Nat} (h : RegionsRo ρ m s ((v, w) :: b :: l) ts) (hk : o + k ≤ b.2)
    (hw : b.1.toNat + b.2 < 2 ^ 64) : RegionsRo ρ m s ([(v, w), (off b.1 o, k)] ++ l) ts := by
  obtain ⟨⟨hrg, hp⟩, htb, hta⟩ := h
  have hfb := hrg b (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpc1 := List.pairwise_cons.mp hp
  have hpc2 := List.pairwise_cons.mp hpc1.2
  have efo : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hmem : ∀ r ∈ l, r ∈ (v, w) :: b :: l := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have hfin : ∀ i < k, InRange b.1 b.2 (off b.1 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ apart_sub_left (hpc2.1 r hr) hk hw, hpc2.2⟩⟩⟩, htb, fun t ht r hr ↦ ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hrg _ List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨⟨by unfold NoWrap; simp only; omega, apart_sub_left hfb.1.2 hk hw⟩, fun i hi ↦ ?_, fun l hl i hi hin ↦ ?_⟩
        · have := hfb.2.1 (o + i) (by simp only at hi; omega)
          simp only
          rwa [off_off']
        · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hin
          exact hfb.2.2 l hl i hi (e ▸ hfin j hj)
      · exact hrg r (hmem r hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_sub (hpc1.1 b List.mem_cons_self) hk hw
    · exact hpc1.1 r (List.mem_cons_of_mem _ hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hta t ht _ List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact apart_sub (hta t ht b (List.mem_cons_of_mem _ List.mem_cons_self)) hk hw
      · exact hta t ht r (hmem r hr)

/-- **`extend_table`**, called from the body: the `Vec` at `v` with the elements `out`; the factors `fs` at the offset `o` of the held block `b`. -/
theorem extend_step {v p : BitVec 64} {L : List (Nat × Nat)} {out : List E} {fs : List Factor} {b : BitVec 64 × Nat} {o : Nat} (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
    (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hx : ExtendSpec ke rt Sr) (Ro : RoAt S σ T pool wp tb cell sc blocks ps m0 (tableRegions ProverX64V3Clmul.Whir.ExtendTable.tables))
    (hT : TablesAt m0 S ProverX64V3Clmul.Whir.ExtendTable.tables) (h32 : (addrOf ".LCPI656_0").toNat % 16 = 0) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Whir.BasisExtendTable.entryLabel)
    (hdi : reg st.data .rdi = v) (hsi : reg st.data .rsi = off b.1 o) (hdx : reg st.data .rdx = BitVec.ofNat 64 fs.length)
    (hvec : VecOfAt st.data.dmem v p 24 8 (EAt st.data.dmem) out) (hold : ∀ b ∈ vecBlock st.data.dmem v 24, b ∈ own)
    (hv : Spot S Sr ps own (vecBlock st.data.dmem v 24) m0 st.data F n L v 24) (hb : b ∈ own) (hbn : b ∉ vecBlock st.data.dmem v 24) (hbv : ∀ q, InRange v 24 q → ¬ InRange b.1 b.2 q)
    (hk : o + 32 * fs.length ≤ b.2) (hfs : ∀ i (hi : i < fs.length), FactorAt st.data.dmem (off (off b.1 o) (32 * i)) fs[i]) (hlen : fs.length < 64) (hfew : out.length + 2 ^ fs.length ≤ 2 ^ 51)
    (hr : Reaches s0 st)
    (cont : ∀ st' σ'' new, st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → SwapStay ps m0 F n L (InRange v 24) own (vecBlock st.data.dmem v 24) st.data st'.data → Reaches s0 st' →
      CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (swapped own (vecBlock st.data.dmem v 24) new) st'.data → new = vecBlock st'.data.dmem v 24 →
      (∀ b ∈ new, b ∉ own ∨ b ∈ vecBlock st.data.dmem v 24) → VecEOf st'.data.dmem v (extendTable out.toArray fs).toList → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', Reaches st st' → AllocAbort st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨cap, hc0, hc1, hc2⟩, hc3, hc4, hc5, hc6, hc7, hc8⟩ := id hvec
  have hbk := hdr_block hc0 hc3 24
  have hc64 : (hdr cap p).cap.toNat = cap := by unfold hdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc0.1]
  obtain ⟨-, hbw, -, -, hbpos, hblt⟩ := own_live h hb
  have whole : ∀ r ∈ own, Lent S Sr ps own m0 st.data [(r.1, r.2)] := fun r hr ↦ by
    have := block_lent H h hF hSr hr (o := 0) (k := r.2) (by omega)
    rwa [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hL : Lent S Sr ps own m0 st.data ((v, 24) :: b :: vecBlock st.data.dmem v 24) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hv.lent _ (List.mem_singleton_self _)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact whole _ hb _ (List.mem_singleton_self _)
      · exact whole r (hold r hr) _ (List.mem_singleton_self _)
  have hone : (vecBlock st.data.dmem v 24).length ≤ 1 := by unfold vecBlock; split <;> simp
  have hpw : ((v, 24) :: b :: vecBlock st.data.dmem v 24).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) hbpos (hv.lent _ (List.mem_singleton_self _)).1 hbw hbv
      · obtain ⟨-, hw, -, -, hpos, -⟩ := own_live h (hold r hr)
        exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) hpos (hv.lent _ (List.mem_singleton_self _)).1 hw fun q hq ↦ hv.old r hr q hq
    · obtain ⟨-, hw, -, -, hpos, -⟩ := own_live h (hold r hr)
      exact Fragment.apart_of_disjoint hbpos hpos hbw hw fun q hq hq' ↦ hbn (own_eq h hb (hold r hr) hq hq' ▸ hr)
    · match vecBlock st.data.dmem v 24, hone with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton _ _
  have hz : ∀ r ∈ (v, 24) :: b :: vecBlock st.data.dmem v 24, r.2 ≠ 0 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · have := (own_live h (hold r hr)).2.2.2.2.1
        omega
  have ht : ∀ t ∈ tableRegions ProverX64V3Clmul.Whir.ExtendTable.tables, 0 < t.2 := by
    unfold tableRegions ProverX64V3Clmul.Whir.ExtendTable.tables
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact Nat.zero_lt_succ _
    · simp only
      rw [NativeProver.Transcript.length_toBytes]
      decide
  have hReg := hL.regionsRo H h (by omega) (by omega) hSr (fun r hr h0 ↦ absurd h0 (hz r hr)) hpw Ro ht fun r hr h0 ↦ absurd h0 (hz r hr)
  have efo : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hfin : ∀ i < 32 * fs.length, InRange b.1 b.2 (off b.1 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hP : ExtendPre rt Sr σ' ⟨v, hdr cap p, out, off b.1 o, fs⟩ st.data := by
    refine ⟨h.rtPre H (by omega) hSr, h.rule H h16 (by omega), hdi, hsi, hdx, ⟨?_, wordAt_of_usizeAt hc3, wordAt_of_usizeAt hc4, ?_⟩, hc6, ?_, ?_, hfs, ?_, hlen, hfew, Ro.tablesAt H h (by omega) hSr hT,
      h32, ?_⟩
    · rw [hc64]; exact wordAt_of_usizeAt hc0
    · rw [hc64]; exact hc1
    · exact esBytes_of hc8
    · rw [hbk]
      exact fun b hb ↦ h.own.live b (hold b hb)
    · exact fun i hi ↦ mapped_in (own_live h hb).1 (hfin i hi)
    · unfold ProverX64V3Clmul.Whir.ExtendTable.Args.regions
      rw [hbk]
      exact regions_sub hReg hk hblt
  refine call_step ((hx σ' _).orAbort (allocEnds_ok _ _ _)) hpc hP hr (fun st' hpc' hsp hQ hr' ↦ ?_) stop
  obtain ⟨σ'', h', hR, hno, ⟨g0, g1, g2, g3⟩, g4, g5, g6, g7, hsw, hmv, hdf⟩ := hQ
  simp only [hbk] at hR hsw hmv
  simp only at hno g0 g1 g2 g3 g4 g5 g6 g7
  have u0 := usizeAt_of_wordAt g0 h'.cap.isLt
  have u1 := usizeAt_of_wordAt g1 h'.ptr.isLt
  have hb' : h'.block 24 = vecBlock st'.data.dmem v 24 := by
    have := hdr_block u0 u1 24
    rwa [show hdr h'.cap.toNat h'.ptr = h' by unfold hdr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at this
  have h1 : (h'.block 24).length ≤ 1 := by unfold VecHdr.block; split <;> simp
  have hpos : ∀ b ∈ h'.block 24, 0 < b.2 := fun b hb ↦ by
    unfold VecHdr.block at hb
    split at hb
    · exact absurd hb List.not_mem_nil
    · rename_i h0
      rw [List.mem_singleton.mp hb]
      exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e)))
  have hk' := swap_kept H h hF hSr hR hold hsp hdf hsw hmv h1 hpos (fun q hq ↦ ((hv.lent _ (List.mem_singleton_self _)).2 q hq).1) hno
  refine cont st' σ'' (h'.block 24) hpc' hsp (swap_stay H hAr h hF hSr hold hR hv) hr' hk' hb' (fun b hb ↦ swap_new h hold hmv hpos hb) ⟨h'.ptr, ⟨_, u0, g3, ?_⟩, u1, usizeAt_of_wordAt g2 (by have := h'.cap.isLt; omega), g4, g5, g6,
    fun i hi ↦ ?_⟩
  · by_cases h0 : h'.cap = 0
    · rw [h0]; decide
    · have hm : (h'.ptr, 24 * h'.cap.toNat) ∈ h'.block 24 := by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _
      have := (own_live hk' (mem_swapped.mpr (.inl hm))).2.2.2.1
      simp only at this
      omega
  · exact esBytes_get g7 hi

end

#guard_axioms extend_step

end ProverAsm.Whir.Open
