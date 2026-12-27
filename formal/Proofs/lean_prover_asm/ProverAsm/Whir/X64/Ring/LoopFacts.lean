module

public import ProverAsm.Whir.X64.Ring.Phi
public import ProverAsm.Whir.X64.Ring.Prep
public import ProverAsm.Bus.X64.LayoutTables.Term.Call
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# The coordinate weights' loops: their facts and the memory they keep

From the tables' loads on, the weights' `4608` bytes at `5248(%rsp)` are the cuts' heap part (`HW`): no region of
the loops' cuts holds them, and the weights the loops stored so far are there (`WeightsAt`). The facts every loop
cut keeps (`WB`): the challenges' copy's (`PA`), the regions past the frame apart from it (`FrameApart`), the
tables' and the frame past the weights' ghosts, `w` and `.LCPI648_1`'s words.

- `sv_keep`, `keeps_gOf`: an edge whose ghosts are all new keeps the others;
- `PA.keepW`, `weightsAt_keep`: a change of memory in the frame below the challenges' copy keeps `PA`, and one
  past the weights stored keeps them;
- `tab_byte`, `tab_load0` …: the tables' bytes are the start's, so their loads are `.LCPI648_0`'s and
  `.LCPI648_1`'s words;
- `ch_load`: the challenges' limbs, loaded from the frame past the weights.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open ProverAsm.Transcript.X64Tier (length_sampledN)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The sixteen challenges of the sponge. -/
abbrev ch16 (sponge : Sponge) : List E := (sampledN sponge 16).1

/-- **The weights' bytes**, `4608` from `5248(%rsp)`: the loops' heap part. -/
def HW (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a => InRange (off (rspOf m0) 5248) 4608 a

/-- **The first `n` weights stored**, weight `w` at `5248 + 24 w(%rsp)`. -/
def WeightsAt (d : DataMem) (m0 : MachineData) (ch : List E) (n : Nat) : Prop :=
  ∀ w < n, EsAt d (off (rspOf m0) (5248 + 24 * w)) [(coordinateWeights ch).getD w 0]

/-- `x`'s limbs in ghosts `i`, `j`, `l`. -/
def L3 (g : Nat → BitVec 64) (i j l : Nat) (x : E) : Prop := g i = lw0 x ∧ g j = lw1 x ∧ g l = lw2 x

/-- The regions past the frame: the GOT slots, the claim, the sponge, the states' buffer, the tables. -/
def outerRs : List (Nat × Nat) := [(18, 8), (19, 8), (20, 48), (28, 240), (26, 1560), (110, 16), (111, 16)]

/-- The regions past the frame are apart from it, with its return slot. -/
def FrameApart (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  ∀ q ∈ outerRs, Apart (g q.1) q.2 (fragBase m0) 18016

/-- The ghosts the loops keep: below `40`, the tables', `w`, `.LCPI648_1`'s words, the frame past the weights'. -/
def Keeps (g g' : Nat → BitVec 64) : Prop :=
  (∀ i < 40, g' i = g i) ∧ ∀ i ∈ [110, 111, 112, 113, 114, 160], g' i = g i

/-- **The facts every loop cut keeps**, at weight `w`: `PA`; the regions past the frame apart from it; the tables at
their labels, aligned; the frame past the weights at `9856(%rsp)`; `w`; `.LCPI648_1`'s words `3`, `4`; the weights
before `w` stored. -/
def WB (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA rt σ0 sc m0 sHat point sponge g d ∧ FrameApart m0 g ∧
    g 110 = (Kraken.Labels.label! tabA).toBitVec ∧ g 111 = (Kraken.Labels.label! tabB).toBitVec ∧
    (g 110).toNat % 16 = 0 ∧ (g 111).toNat % 16 = 0 ∧ g 160 = fragBase m0 + BitVec.ofNat 64 9864 ∧
    g 112 = BitVec.ofNat 64 w ∧ w < 192 ∧ g 113 = 3#64 ∧ g 114 = 4#64 ∧ WeightsAt d.dmem m0 (ch16 sponge) w

end

end

/-! ## Ghosts -/

public section

theorem sv_keep {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : sv σ j = .var j := by
  unfold sv
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨k', v⟩ := q
    have hq : k' ≠ j := h _ List.mem_cons_self
    simp only [List.lookup, show (j == k') = false from beq_false_of_ne (Ne.symm hq)]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- **An edge whose ghosts are all new keeps the others.** -/
theorem keeps_gOf [Kraken.Labels] {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q => decide (40 ≤ q.1) && !([110, 111, 112, 113, 114, 160].contains q.1)) = true)
    (env : Env) : Keeps env.vars (gOf σ env) := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hσ
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> unfold gOf <;>
    rw [sv_keep fun q hq he => ?_] <;> try rfl
  · have := (hσ q hq).1; omega
  · have h2 := (hσ q hq).2
    rw [he] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h2 (by decide)

theorem Keeps.trans {g g' g'' : Nat → BitVec 64} (h : Keeps g g') (h' : Keeps g' g'') : Keeps g g'' :=
  ⟨fun i hi => (h'.1 i hi).trans (h.1 i hi), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩

theorem Keeps.frameApart {m0 : MachineData} {g g' : Nat → BitVec 64} (h : Keeps g g') (hf : FrameApart m0 g)
    (h26 : g' 26 = g 26) : FrameApart m0 g' := by
  intro q hq
  have e : g' q.1 = g q.1 := by
    have hq' := hq
    simp only [outerRs, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.1 18 (by decide)
    · exact h.1 19 (by decide)
    · exact h.1 20 (by decide)
    · exact h.1 28 (by decide)
    · exact h26
    · exact h.2 110 (by simp)
    · exact h.2 111 (by simp)
  rw [e]
  exact hf q hq

end

/-! ## Loads -/

public section

/-- **A word loaded from bytes in memory**: eight bytes of `bs` from `o'`, which are `w`'s. -/
theorem load_of_bytes [Kraken.Labels] {env : Env} {r o o' : Nat} {a : BitVec 64} {bs : List UInt8} {w : UInt64}
    (h : BytesAt env.mem0 a bs) (hb : env.base r + BitVec.ofNat 64 o = a + BitVec.ofNat 64 o')
    (hw : ∀ i : Fin 8, bs[o' + i.val]? = (wordBytes w)[i.val]?) : env.load r o 8 = w.toBitVec :=
  NativeRustcProverX64.Transcript.load_word fun i hi => by
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have e := hw ⟨i, hi8⟩
    rw [List.getElem?_eq_getElem hi] at e
    have hl : o' + i < bs.length := by
      rcases Nat.lt_or_ge (o' + i) bs.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at e
        cases e
    rw [List.getElem?_eq_getElem hl] at e
    rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, h (o' + i) hl, Option.some.inj e]

open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length E_limb_bytes) in
/-- Limb `j` of scalar `i`'s bytes in scalars' bytes. -/
theorem ch_limb : ∀ {ch : List E} {i j : Nat} (hi : i < ch.length) (hj : j < 3) (t : Fin 8),
    (ch.flatMap E.toBytes)[24 * i + 8 * j + t.val]? = (wordBytes (ch[i].limb ⟨j, hj⟩).lane)[t.val]?
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | x :: ch, 0, j, _, hj, t => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [E_toBytes_length]; omega),
      List.getElem?_eq_getElem (by rw [E_toBytes_length]; omega), List.getElem?_eq_getElem (by simp [wordBytes])]
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [E_limb_bytes x ⟨j, hj⟩ t.val t.isLt]
  | x :: ch, i + 1, j, hi, hj, t => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [E_toBytes_length]; omega), E_toBytes_length,
      show 24 * (i + 1) + 8 * j + t.val - 24 = 24 * i + 8 * j + t.val by omega,
      ch_limb (ch := ch) (by simp at hi; omega) hj t]
    rfl

end

/-! ## Memory -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **`PA` is kept by a change of memory in the frame below the challenges' copy.** -/
theorem PA.keepW (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hP : PA rt σ0 sc m0 sHat point sponge g d) (hdf : d'.df = false)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 9888) (hg : ∀ i < 40, g' i = g i) :
    PA rt σ0 sc m0 sHat point sponge g' d' := by
  obtain ⟨hPC, hfs, hch⟩ := hP
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hlen : ((sampledN sponge 16).1.flatMap E.toBytes).length = 384 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, length_sampledN]
  refine ⟨(PC.keep h hS hoff hPC hdf (hs.mono fun a ha => .inl ⟨(hW a ha).1, by have := (hW a ha).2; omega⟩)
      fun σ hσ => hσ.frame hk hs fun a ha => sampleW_rt h hS hoff hσ.2.2.2.1 (.inl (hW a ha).1)).congr hg,
    ProverAsm.Transcript.X64Tier.FsAt.keep hfs hs fun i hi hw => ps_not_frag h hS i hi (hW _ hw).1,
    fun i hi => (hs _ fun hw => ?_).trans (hch i hi)⟩
  have hi' : i < 384 := hlen ▸ hi
  have := (hW _ hw).2
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

omit [Host] in
/-- **The weights stored are kept** by a change of memory past them. -/
theorem weightsAt_keep {d d' : DataMem} {ch : List E} {n : Nat} (hw : WeightsAt d m0 ch n) (hn : n ≤ 192)
    (hnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ a, W a → a.toNat < (rspOf m0).toNat + 5248 ∨ (rspOf m0).toNat + 5248 + 24 * n ≤ a.toNat) :
    WeightsAt d' m0 ch n := fun w hwn => by
  obtain ⟨h1, h2⟩ := hw w hwn
  refine ⟨h1, fun i hi => (hs _ fun ha => ?_).trans (h2 i hi)⟩
  have hi' : i < 24 := by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi; simpa using hi
  have := hW _ ha
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

omit [Host] in
/-- The loops' dirty ranges: in regions 0, 4 and 8, each inside its region. -/
theorem dirtyL_regions : ∀ q ∈ dirtyL, (q.1 = 0 ∨ q.1 = 4 ∨ q.1 = 8) ∧
    q.2.2 ≤ ((rsL[q.1]?).map (·.2)).getD 0 := by
  decide

/-- **A table's bytes at a loop cut are the start's**: a region `r` of the cut that is neither the frame's nor the
sponge's, at a table's label, apart from the frame. -/
theorem tab_bytes (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) A P g st (rtRel σ0.own)) (hd : A.dirty = dirtyL)
    (hro : A.ro = [1, 2, 3, 6, 7]) (hrs : ∀ r < 9, A.rs[r]? = rsL[r]?) {r : Nat} (hr : r = 6 ∨ r = 7)
    {t : Label × List UInt8} (ht : t ∈ openTables) (hl : t.2.length = 16)
    (hb : (A.envAt k g st.data).regions[r]? = some ((Kraken.Labels.label! t.1).toBitVec, 16))
    (hap : Apart (Kraken.Labels.label! t.1).toBitVec 16 (fragBase m0) 18016) :
    BytesAt st.data.dmem (Kraken.Labels.label! t.1).toBitVec t.2 := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw' : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  obtain ⟨-, -, -, -, htab, -⟩ := h
  have hT := htab t ht
  have hRnw := hA.wf.noWrap r _ _ hb
  intro i hi
  have hi' : i < 16 := hl ▸ hi
  have hx : ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat =
      (Kraken.Labels.label! t.1).toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine (hA.frame _ fun hw => ?_).trans (hT.1.1 i hi)
  rcases hw with hw | hw | hw | hw
  · obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hw
    rw [hd] at hq
    obtain ⟨hq1, hsz⟩ := dirtyL_regions q hq
    have hq9 : q.1 < 9 := by omega
    have hb'' : (A.regions g)[q.1]? = some (b', sz) := hb'
    rw [Cut.regions_get, hrs _ hq9] at hb''
    have hsz' : ((rsL[q.1]?).map (·.2)).getD 0 = sz := by
      cases e : rsL[q.1]? with
      | none => rw [e] at hb''; cases hb''
      | some p => rw [e] at hb''; cases hb''; rfl
    have hne : q.1 ≠ r := by omega
    have hnro : q.1 ∉ (A.envAt k g st.data).roRegions := by
      show q.1 ∉ A.ro
      rw [hro]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have := hA.wf.disjointOf q.1 r b' _ sz 16 hnro hne hb' hb
    rw [hx] at h1 h2
    omega
  · have ho : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
    unfold HW at hw
    rw [inRange_iff (by rw [ho]; omega), ho, hx] at hw
    unfold Apart at hap
    rw [fragBase_toNat hR8] at hap
    omega
  · exact hw.2 ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)),
      by rw [hl]; exact inRange_add hi'⟩
  · unfold Unm at hw
    rw [hT.1.1 i hi] at hw
    cases hw

/-- **A loop cut's region 0** is the frame below the weights. -/
theorem loop_region0 {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs[0]? = some (17, 5256)) (d : MachineData) :
    (A.envAt k g d).regions[0]? = some (fragBase m0, 5256) :=
  region0 hA (size := 5248) hrs d

/-- **A write to the frame below the weights** is a frame byte below `5248(%rsp)`. -/
theorem lim0_byte {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs[0]? = some (17, 5256)) (hR8 : 8 ≤ (rspOf m0).toNat)
    (hnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 5256)) = true) {a : BitVec 64}
    (ha : InLim (A.envAt k g st.data) lim a) : InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 5248 := by
  have hf := inFrag_of_inLim (loop_region0 hA hrs st.data) (size := 5248)
    (by unfold NoWrap; rw [fragBase_toNat hR8]; omega) hl ha
  unfold InFrag at hf
  rw [inRange_iff (by rw [fragBase_toNat hR8]; omega), fragBase_toNat hR8] at hf
  exact ⟨by unfold InFrag; rw [inRange_iff (by rw [fragBase_toNat hR8]; omega), fragBase_toNat hR8]; omega,
    by omega⟩

end

end ProverAsm.Whir.X64.Ring
