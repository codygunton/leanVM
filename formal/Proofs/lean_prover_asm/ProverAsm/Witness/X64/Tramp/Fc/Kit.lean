module

public import ProverAsm.Witness.X64.Tramp.Fc.Task
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverAsm.Witness.X64.Tramp.Run.PadPiece
public import ProverAsm.Witness.X64.Tramp.Run.Slice
public import ProverAsm.Runtime.RunKept

/-!
# `from_committed`'s trampoline: facts at its cuts

What the steps between the cuts from the gather on use, at a cut whose first nine regions are the
head's (`rs9`) and whose dirty ranges are the pushes and the frame's region:

- `fr_add`: the frame's offset `o` is the frame region's offset `o + 8`;
- `regions_fixed9`: every byte of the first nine regions is fixed (`FixedByte`);
- `Ok.dirtyIn`: the dirty ranges are on the claim's stack;
- `Ok.sameAt`: a byte off the claim's stack, the runtime and the extent, data memory at the entry,
  is as at the entry;
- `Ok.rspAt`, `Ok.frameWordAt`: RSP the frame, and the frame's known words as words in memory;
- `Ok.blockOff`: a byte of a block the trampoline allocated is no fixed byte, not the column's, not
  one of the claim's of the extent;
- `ran`: a run of the claim's segment changes only what the claim may write.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne knownWord wordAt_known)

@[expose] public section

/-- The extent's bytes. -/
abbrev extBytes (x : Ctx) : Nat := 8 * (25 * (12800 * x.written))

/-- The frame's offset `o` is the frame region's offset `o + 8`. -/
theorem fr_add (x : Ctx) (o : Nat) :
    x.fr - 8#64 + BitVec.ofNat 64 (o + 8) = x.fr + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- Two ranges apart share no byte. -/
theorem not_both {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h1 : InRange a n p) (h2 : InRange b m p) : False := by
  unfold InRange at h1 h2
  unfold Apart at hap
  unfold NoWrap at ha hb
  rw [BitVec.toNat_sub] at h1 h2
  have := p.isLt
  omega

/-- A region below `9` of a cut whose first nine regions are the head's is the head's. -/
theorem regions_take9 {c : Cut2} (hc : c.rs.take 9 = rs9) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : r < 9) (h : (c.regions g)[r]? = some (b, n)) :
    (c49.regions g)[r]? = some (b, n) := by
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hc] at h
  rw [Cut.regions_get]
  exact h

section
variable [Host] {k : Nat} {x : Ctx} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A byte of the claim's stack is data memory at a cut. -/
theorem Ok.stackAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) {p : BitVec 64}
    (hp : scratchRet x.m0 x.S p) : (st.data.dmem.get? p).isSome :=
  hA.kept.off _ (hx.stackOff hp).1 (hx.stackMapped hp)

/-- A byte of the claim's blocks of the extent was data memory at the entry. -/
theorem Ok.mineUnm (hx : Ok x) {p : BitVec 64} (hp : x.Mine p) : ¬ Unm x.m0 p := fun hu ↦ by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange (hx.exts_in hp)
  unfold Unm at hu
  have := hx.extMapped j hj
  rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

/-- A byte of the claim's blocks of the extent is data memory at a cut. -/
theorem Ok.extAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) {p : BitVec 64}
    (hp : x.Mine p) : (st.data.dmem.get? p).isSome := by
  obtain ⟨j, hj, e⟩ := Tramp.eq_add_of_inRange (hx.exts_in hp)
  exact hA.kept.off _ (hx.mineOff hp).2 (by rw [e]; exact hx.extMapped j hj)

/-- **Every byte of the first nine regions is fixed**, at a cut whose first nine regions and labels
are the head's, with the base ghosts' meanings. -/
theorem regions_fixed9 (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hc : c.rs.take 9 = rs9)
    (hl : c.labels = labs) (hb : BaseG x g) {r : Nat} {b : BitVec 64} {n : Nat} (hr9 : r < 9)
    (hr : (c.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    FixedByte x (b + BitVec.ofNat 64 i) := by
  have h4 : c.rs.take 4 = rs6.take 4 := by
    rw [show c.rs.take 4 = (c.rs.take 9).take 4 by rw [List.take_take]; rfl, hc]; rfl
  obtain ⟨g17, g5, g18, g19⟩ := base_ghosts hx hA h4 hl
  obtain ⟨⟨g20, g21⟩, -, g22, g23, g24, -⟩ := hb
  have word : ∀ q ∈ x.ws, ∀ i < 8, FixedByte x (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ .inr (.inl ⟨q, hq, i, hi, rfl⟩)
  rcases regions_rs9 (c := c49) rfl (regions_take9 hc hr9 hr) with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩
  · rw [g17]; exact hx.pushFixed hi
  · rw [g5]; exact word _ data_mem i hi
  · rw [g18]; exact .inr (.inr ⟨_, calloc_mem, by decide, i, hi, rfl⟩)
  · rw [g19]; exact .inr (.inr ⟨_, free_mem, by decide, i, hi, rfl⟩)
  · rw [g20]; exact .inl ⟨(hx.frameByte hi).2.1, (hx.frameByte hi).2.2⟩
  · rw [g21]
    obtain ⟨q, hq, j, hj, e⟩ := closureByte (x := x) hi
    rw [e]; exact word q hq j hj
  · rw [g22]; exact word _ np_mem i hi
  · rw [g23]; exact word _ dp_mem i hi
  · rw [g24]
    obtain ⟨q, hq, j, hj, e⟩ := slByte (x := x) hi
    rw [e]; exact word q hq j hj

/-- **A known word's bytes are fixed**: a word of a region below `9` that fits in it. -/
theorem wordFixed (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hc : c.rs.take 9 = rs9)
    (hl : c.labels = labs) (hb : BaseG x g) {w : Write} (hr9 : w.r < 9)
    (hfit : w.off + w.n ≤ sizeAt c.toCut w.r) {d : MachineData} :
    ∀ i < w.n, FixedByte x ((c.envAt k g d).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro i hi
  obtain ⟨b, sz, hb', hsz⟩ := regions_of_sizeAt (A := c.toCut) (g := g) hfit (by omega)
  have hb'' : (c.envAt k g d).regions[w.r]? = some (b, sz) := hb'
  rw [Env.base_eq hb'']
  exact regions_fixed9 hx hA hc hl hb hr9 hb' (by omega)

/-- **The dirty ranges are on the claim's stack**: the pushes and the frame's region. -/
theorem Ok.dirtyIn (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) c.dirty a) : scratchRet x.m0 x.S a := by
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have reg : ∀ r < 9, ∀ b sz, (c.regions g)[r]? = some (b, sz) → b = g (rs9[r]!).1 :=
    fun r hr b sz h ↦ by
      rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hrs] at h
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
        simp [rs9, rs6] at h
        exact h.1.symm
  obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := h
  rw [hd] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have e := reg 0 (by decide) b sz hb
    rw [e, show (rs9[0]!).1 = 17 from rfl, g17] at h1 h2
    exact hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2
  · have e := reg 4 (by decide) b sz hb
    exact hx.frameIn (b := b) (by rw [e]; exact h20) (lo := 0) (hi := 1416) (by decide) h1 h2

/-- **A byte off the claim's stack, the runtime and the extent**, data memory at the entry, is as at
the entry. -/
theorem Ok.sameAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.ext (extBytes x) a) {p : BitVec 64}
    (h1 : ¬ scratchRet x.m0 x.S p) (h2 : ¬ x.Oth p) (h3 : ¬ InRange x.ext (extBytes x) p)
    (h4 : (x.m0.dmem.get? p).isSome) : st.data.dmem.get? p = x.m0.dmem.get? p :=
  hA.frame p fun h ↦ by
    rcases h with h | h | h | h
    · exact h1 (hx.dirtyIn hA hrs hd h20 h)
    · exact h3 (hH _ h)
    · rcases h with h | h
      · exact h1 (hx.outLow h)
      · exact h2 h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4

/-- **A byte of the committed column is as at the entry.** -/
theorem Ok.colSame (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.ext (extBytes x) a) {j : Nat} (hj : j < 200 * x.n) :
    st.data.dmem.get? (x.cm + BitVec.ofNat 64 j) = x.m0.dmem.get? (x.cm + BitVec.ofNat 64 j) := by
  have hin : InRange x.cm (200 * x.n) (x.cm + BitVec.ofNat 64 j) := Run.inRange_add hj
  have ho := hx.colOff _ hin
  exact hx.sameAt hA hrs hd h20 hH ho.1 (fun h ↦ h (.inl ho.2))
    (fun he ↦ not_both hx.colExt hx.colNoWrap hx.extNoWrap hin he) (hx.colMapped j hj)

/-- RSP at a cut whose template has it at the frame region's offset `8`: the frame. -/
theorem rspAt (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hr : c.S.reg .rsp = some (.ptr 4 8)) (h20 : g 20 = x.fr - 8#64) : rspOf st.data = x.fr := by
  rw [show rspOf st.data = _ from hA.m.regs .rsp _ hr]
  have hb : (c.envAt k g st.data).regions[4]? = some (g 20, 1416) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) (by decide), hrs]; rfl
  show (c.envAt k g st.data).base 4 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq hb, h20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- **A known word of the frame**, at the frame's offset `o` (the region's `o + 8`). -/
theorem frameWordAt (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (h20 : g 20 = x.fr - 8#64) {o : Nat} {v : Sym} (hw : (⟨4, o + 8, 8, v⟩ : Write) ∈ c.words) :
    WordAt st.data.dmem (x.fr + BitVec.ofNat 64 o) 8 (v.eval (c.envAt k g st.data)).toNat := by
  have h : WordAt st.data.dmem ((c.envAt k g st.data).base 4 + BitVec.ofNat 64 (o + 8)) 8
      (v.eval (c.envAt k g st.data)).toNat := Run.wordAt_of_known fun i hi ↦ hA.m.known _ hw i hi
  have hb : (c.envAt k g st.data).regions[4]? = some (g 20, 1416) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) (by decide), hrs]; rfl
  rw [Env.base_eq hb, h20, fr_add] at h
  exact h

/-- **A byte that is not the claim's own**, as those of its blocks are, is no fixed byte, not the column's, not one of the claim's blocks of
the extent and not on its stack. -/
theorem Ok.blockOff (hx : Ok x) {p : BitVec 64} (hp : x.Oth p) :
    ¬ FixedByte x p ∧ ¬ InRange x.cm (200 * x.n) p ∧ ¬ x.Mine p ∧ ¬ scratchRet x.m0 x.S p :=
  ⟨fun hf ↦ (hx.fixed_off hf).1 hp, fun hc ↦ hp (.inl (hx.colOff p hc).2), fun he ↦ (hx.mineOff he).2 hp, fun hs ↦ (hx.stackOff hs).1 hp⟩

/-- **A byte a walk wrote in the frame's region** is on the claim's stack. -/
theorem Ok.limIn (hx : Ok x) (hrs : c.rs.take 9 = rs9) (h20 : g 20 = x.fr - 8#64) {d : MachineData}
    {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q.1 = 4 ∧ q.2.2 ≤ 1416) {a : BitVec 64}
    (h : InLim (c.envAt k g d) l a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨h4, hhi⟩ := hl q hq
  rw [h4] at hb
  have hb4 : (c.envAt k g d).regions[4]? = some (g 20, 1416) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) (by decide), hrs]; rfl
  rw [hb4] at hb
  cases hb
  exact hx.frameIn (b := g 20) h20 hhi h1 h2

/-- **A walk's leaf after a failed allocation**, RSP the frame: the machine reaches `FailStop`. -/
theorem stopLeaf (href : Host.refuses) (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0.code k) (hx : Ok x)
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9) (h20 : g 20 = x.fr - 8#64)
    {S : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) S st1.data)
    (hr : S.reg .rsp = some (.ptr 4 8)) (hd : S.reg .rdi = some (.lit 8)) {i : Nat} (hi : i ∈ stopSites)
    (hpc : st1.pc = Host.addrOf (k + i)) {bs : List (BitVec 64 × Nat)} : Eventually (x.code bs) FailStop st1 := by
  have hb4 : (c.envAt k g st.data).regions[4]? = some (g 20, 1416) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) (by decide), hrs]; rfl
  have hrsp : rspOf st1.data = x.fr := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
    show (c.envAt k g st.data).base 4 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb4, h20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hk := hm.kept_ro hA.wf
  have hdi : reg st1.data .rdi = 8#64 := hm.regs .rdi _ hd
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc hrsp hk hdi
  subst hpc
  have hnw := hx.frameNoWrap
  refine stop_at href hp hi (m := d1) (by rw [hdi]; decide) ?_ ?_ (hx.belowIn8 hrsp bs)
  · rw [hrsp]
    exact fun j hj ↦ hk _ (hx.stackAt hA (hx.frameByte (i := j) (by omega)).2.1)
  · rw [hrsp]
    unfold NoWrap at hnw ⊢
    omega

/-- The frame's region, region `4` of a cut whose first nine regions are the head's. -/
theorem region4At (hrs : c.rs.take 9 = rs9) {d : MachineData} :
    (c.envAt k g d).regions[4]? = some (g 20, 1416) := by
  show (c.regions g)[4]? = _
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) (by decide), hrs]; rfl

/-- **A cut's words miss a write** in the outer memory, where there was no data memory, or in the
ranges `[lo, hi)` of the frame's region `L`, which the words of region `4` avoid. -/
theorem Ok.wordsAvoid (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hl : c.labels = labs) (hborn : c.born = []) (hro : 4 ∉ c.ro) (hb : BaseG x g)
    {W : BitVec 64 → Prop} {L : List (Nat × Nat)} (hL : ∀ q ∈ L, q.1 < q.2 ∧ q.2 ≤ 1416)
    {X : BitVec 64 → Prop} (hX : ∀ p, X p → ¬ FixedByte x p)
    (hW : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ X p ∨
      ∃ q ∈ L, InRange (g 20 + BitVec.ofNat 64 q.1) (q.2 - q.1) p)
    {w : Write} (hr9 : w.r < 9) (hfit : w.off + w.n ≤ sizeAt c.toCut w.r)
    (h4 : w.r = 4 → ∀ q ∈ L, w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off) :
    ∀ i < w.n, ¬ W ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro i hi hw
  obtain ⟨b, sz, hb', hsz⟩ := regions_of_sizeAt (A := c.toCut) (g := g) hfit (by omega)
  have hb'' : (c.envAt k g st.data).regions[w.r]? = some (b, sz) := hb'
  rw [Env.base_eq hb''] at hw
  have hj : w.off + i < sz := by omega
  have hb4 := region4At (k := k) (g := g) (d := st.data) hrs
  have nw4 := hA.wf.noWrap 4 _ _ hb4
  have nwr := hA.wf.noWrap w.r _ _ hb''
  rcases hW _ hw with h | h | h | ⟨q, hq, h⟩
  · exact hA.outer w.r b sz hb' (by rw [hborn]; exact List.not_mem_nil) _ hj h
  · have := (hx.fixed_off (regions_fixed9 hx hA hrs hl hb hr9 hb' hj)).2.1
    exact this h
  · exact hX _ h (regions_fixed9 hx hA hrs hl hb hr9 hb' hj)
  · obtain ⟨hq1, hq2⟩ := hL q hq
    unfold InRange at h
    have e2 := toNat_add_ofNat (g 20) q.1 (by omega)
    by_cases hr : w.r = 4
    · rw [hr, hb4] at hb''
      simp only [Option.some.injEq, Prod.mk.injEq] at hb''
      obtain ⟨rfl, rfl⟩ := hb''
      have e1 := toNat_add_ofNat (g 20) (w.off + i) (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      rcases h4 hr q hq with h' | h' <;> omega
    · have hd := hA.wf.disjointOf 4 w.r _ _ _ _ hro (Ne.symm hr) hb4 hb''
      have e1 := toNat_add_ofNat b (w.off + i) (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      have := (b + BitVec.ofNat 64 (w.off + i)).isLt
      omega

/-- **A byte of a range of the frame's region is in its dirty range.** -/
theorem inLimFrame (hrs : c.rs.take 9 = rs9) (hd : (4, 0, 1416) ∈ c.dirty)
    (hnw : NoWrap (g 20) 1416) {d : MachineData} {lo hi : Nat} (hlo : lo < hi) (hhi : hi ≤ 1416)
    {a : BitVec 64} (h : InRange (g 20 + BitVec.ofNat 64 lo) (hi - lo) a) :
    InLim (c.envAt k g d) c.dirty a := by
  refine ⟨(4, 0, 1416), hd, g 20, 1416, region4At hrs, ?_⟩
  unfold InRange at h
  unfold NoWrap at hnw
  have e2 := toNat_add_ofNat (g 20) lo (by omega)
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  simp only
  omega

/-- **The constants at a cut**, as at the entry. -/
theorem Ok.tablesAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.ext (extBytes x) a) :
    ProverAsm.Witness.X64.Lanes.TablesIn st.data.dmem fcRdTables := fun t ht ↦ by
  obtain ⟨hby, hnw, hal⟩ := hx.tables t ht
  refine ⟨fun i hi ↦ ?_, hnw, hal⟩
  have hin : ProverAsm.Witness.X64.Lanes.InTables fcRdTables
      (ProverAsm.Witness.X64.Lanes.tableAddr t + BitVec.ofNat 64 i) := ⟨t, ht, Run.inRange_add hi⟩
  have ho := hx.tabOff _ hin
  rw [hx.sameAt hA hrs hd h20 hH ho.1 (fun h ↦ h (.inl ho.2.1)) ho.2.2 (by rw [hby i hi]; rfl)]
  exact hby i hi

/-- A byte of the constants is the claim's to read, so in none of its blocks. -/
theorem Ok.tableNotBlock (hx : Ok x) {p : BitVec 64}
    (hp : ProverAsm.Witness.X64.Lanes.InTables fcRdTables p) : ¬ x.Oth p := fun h ↦ h (.inl (hx.tabOff p hp).2.1)

/-- A byte of a block that the claim holds. -/
theorem _root_.ProverAsm.Witness.X64.Tramp.Fc.Ctx.Held.block {bs : List (BitVec 64 × Nat)} (h : x.Held bs)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) : x.Oth p := by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hp
  exact h.1 b hb j hj

/-- The trampoline's three blocks are apart. -/
theorem held_apart3 {a b c' : BitVec 64} {n : Nat} (h : x.Held [(a, n), (b, n), (c', n)]) :
    Apart a n b n ∧ Apart a n c' n ∧ Apart b n c' n := by
  have hp := h.2
  simp only [List.pairwise_cons] at hp
  exact ⟨hp.1 (b, n) (by simp), hp.1 (c', n) (by simp), hp.2.1 (c', n) (by simp)⟩

/-- A byte of the extent is no fixed byte. -/
theorem Ok.extNotFixed (hx : Ok x) {p : BitVec 64} (hp : InRange x.ext (extBytes x) p) :
    ¬ FixedByte x p := by
  rintro (⟨hs, -⟩ | ⟨q, hq, i, hi, rfl⟩ | ⟨l, hl, -, i, hi, rfl⟩)
  · exact hx.extOff p hp hs
  · exact hx.wordsExt q hq i hi hp
  · exact hx.extGot _ hp l hl i hi (Tramp.inRange_one.mpr rfl)

/-- A word's value reads only ghosts below `n`, literals and labels, through operations. -/
def pureLt (n : Nat) : Sym → Bool
  | .var j => decide (j < n)
  | .lit _ => true
  | .label _ => true
  | .bin _ _ a b => pureLt n a && pureLt n b
  | .un _ _ a => pureLt n a
  | _ => false

theorem eval_pureLt {n : Nat} {E E' : Env} (hv : ∀ j < n, E.vars j = E'.vars j) :
    ∀ v : Sym, pureLt n v = true → v.eval E = v.eval E'
  | .var j, h => by simp only [pureLt, decide_eq_true_eq] at h; simp only [Sym.eval, hv j h]
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [pureLt, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_pureLt hv a h.1, eval_pureLt hv b h.2]
  | .un _ _ a, h => by
    simp only [pureLt] at h
    simp only [Sym.eval, eval_pureLt hv a h]

/-- **A piece between two cuts from the gather on**, by its contract: the piece writes only the
outer memory, what was not data memory, the heap part's bytes in the extent, or ranges `L` of the
frame's region; `B` has `A`'s regions, the ghosts below `n` kept (`g'`), and its words are `A`'s
(of values that read ghosts below `n` only, their bytes avoiding `L`) or hold in memory after the
piece. -/
theorem Ok.piece (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) {B : Cut2}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P' : (Nat → BitVec 64) → MachineData → Prop}
    {g' : Nat → BitVec 64} {st' : MachineState} {n : Nat} (hn : 29 ≤ n) (hg : ∀ j < n, g' j = g j)
    (hrs : c.rs = rs9) (hl : c.labels = labs) (hborn : c.born = []) (hro : 4 ∉ c.ro)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (hb : BaseG x g)
    (hBrs : B.rs = c.rs) (hBro : B.ro = c.ro) (hBborn : B.born = c.born) (hBd : B.dirty = c.dirty)
    (hBl : B.labels = c.labels) (hBal : B.aliases = baseAliases ++ [])
    (hBbd : B.bounds = [frameAlign]) (hBv : B.vregs = []) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hHH : ∀ a, H g a → H' g' a) (hHx : ∀ a, H' g' a → InRange x.ext (extBytes x) a)
    (hkept : Kept st.data.dmem st'.data.dmem) {W : BitVec 64 → Prop}
    (hframe : SameOutside st.data.dmem st'.data.dmem W) {L : List (Nat × Nat)}
    (hL : ∀ q ∈ L, q.1 < q.2 ∧ q.2 ≤ 1416)
    (hW : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ H' g' p ∨
      ∃ q ∈ L, InRange (g 20 + BitVec.ofNat 64 q.1) (q.2 - q.1) p)
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g' st'.data))
    (hwords : ∀ w ∈ B.words, (w ∈ c.words ∧ pureLt n w.v = true ∧ w.r < 9 ∧
      w.off + w.n ≤ sizeAt c.toCut w.r ∧ (w.r = 4 → ∀ q ∈ L, w.off + w.n ≤ q.1 ∨ q.2 ≤ w.off)) ∨
      ∀ i < w.n, st'.data.dmem.get? ((B.envAt k g' st'.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (B.envAt k g' st'.data)) i))
    (hP : P' g' st'.data) : At2 k x.m0 48 x.Out H' B P' g' st' (rtRel x.Oth) := by
  have f20 := hb.1.1
  have hnw : NoWrap (g 20) 1416 := by rw [f20]; exact hx.frameNoWrap
  have hrs9 : c.rs.take 9 = rs9 := by rw [hrs]; rfl
  have hgr : ∀ q ∈ c.rs, g' q.1 = g q.1 := fun q hq ↦ hg _ (by
    rw [hrs] at hq; simp only [rs9, rs6, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq; rcases hq with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) <;>
      simp <;> omega)
  have hb' : BaseG x g' := by
    obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hb
    exact ⟨⟨(hg 20 (by omega)).trans f20, (hg 21 (by omega)).trans f21⟩, (hg 26 (by omega)).trans f26,
      (hg 22 (by omega)).trans f22, (hg 23 (by omega)).trans f23, (hg 24 (by omega)).trans f24,
      (hg 28 (by omega)).trans f28⟩
  have hab := base_aliases_bounds (k := k) (d := st'.data) (B := B) hx
    (by rw [hBrs]; exact hrs9) hBal hBbd hb' fun q hq ↦ by cases hq
  have hreg : B.regions g' = c.regions g := regions_same hBrs hgr
  have hbase : ∀ r, (B.envAt k g' st'.data).base r = (c.envAt k g st.data).base r := fun r ↦ by
    show (((B.regions g')[r]?).map (·.1)).getD 0 = (((c.regions g)[r]?).map (·.1)).getD 0
    rw [hreg]
  refine hA.ofRange hpc hBrs hBro hBborn hgr (fun j hj ↦ hg j (by omega))
    (fun q hq ↦ by rw [hBd]; exact hq) hHH hkept hframe (fun a h ↦ ?_)
    (Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) hab.1
      (fun p hp ↦ by rw [hBv] at hp; cases hp) hab.2) hP
  · rcases hW a h with h | h | h | ⟨q, hq, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · refine .inl (inLimFrame (c := B) (g := g') (by rw [hBrs]; exact hrs9) (by rw [hBd, hd]; simp)
        (by rw [hg 20 (by omega)]; exact hnw) (hL q hq).1 (hL q hq).2 ?_)
      rw [hg 20 (by omega)]; exact h
  · rcases hwords w hw with ⟨hwA, hpure, hr9, hfit, h4⟩ | hnew
    · show st'.data.dmem.get? ((B.envAt k g' st'.data).base w.r + _) = _
      rw [hbase, hframe _ (hx.wordsAvoid hA hrs9 hl hborn hro hb hL (X := H' g')
          (fun p hp ↦ hx.extNotFixed (hHx p hp)) hW hr9 hfit h4 i hi),
        eval_pureLt (E' := c.envAt k g st.data) (fun j hj ↦ hg j hj) _ hpure]
      exact hA.m.known w hwA i hi
    · exact hnew i hi
  · show (B.envAt k g' st'.data).base p.2 = _
    rw [hbase]
    exact hA.m.labels p.1 p.2 (by
      show List.lookup p.1 c.labels = _
      rw [hBl, hl] at hp; rw [hl]; revert hp; decide +revert)

/-- **The regions from the gather to the slot's read are within the claim's bytes**: only the pushes and the frame are written. -/
theorem cut_in10 (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hc : c.rs = rs10) (hl : c.labels = labs)
    (hro : c.ro = [1, 2, 3, 5, 6, 7, 8, 9]) (hb : BaseG x g) {t : Nat} (ht : t < x.written)
    (h39 : g 39 = x.arr + BitVec.ofNat 64 (16 * t)) (bs : List (BitVec 64 × Nat)) :
    c.In (AllocRd x.S x.R x.W x.m0 bs) (AllocWr x.S x.W x.m0 bs) g := fun r b n hr i hi ↦ by
  rw [hro]
  rcases regions_rs10 hc hr with ⟨hr9, hr'⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨hx.fixed_rd (regions_fixed9 hx hA (by rw [hc]; rfl) hl hb hr9 hr hi) bs, fun hw ↦ .inr (.inl ?_)⟩
    rcases regions_rs9 (c := c49) rfl hr' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [(base_ghosts hx hA (by rw [hc]; rfl) hl).1]; exact (hx.pushByte hi).2
    iterate 3 exact absurd (by decide) hw
    · rw [hb.1.1]; exact (hx.frameByte hi).2.1
    all_goals exact absurd (by decide) hw
  · obtain ⟨q, hq, j, hj, e⟩ := slotByte ht hi
    rw [h39, e]
    exact ⟨.inl (hx.wordsR q hq j hj).1, fun hw ↦ absurd (by decide) hw⟩

/-- The three blocks of a task: `u`, the state, the inputs. -/
abbrev blks (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 34, 102400), (g 33, 102400), (g 32, 102400)]

/-- The task and its blocks are the same. -/
def SameT (g g' : Nat → BitVec 64) : Prop := g' 25 = g 25 ∧ blks g' = blks g

omit [Host] in
theorem SameT.trans {g g' g'' : Nat → BitVec 64} (h : SameT g g') (h' : SameT g' g'') : SameT g g'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- A byte of the claim's stack is its to read and write. -/
theorem ownStk {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : scratchRet x.m0 x.S q) :
    AllocRd x.S x.R x.W x.m0 bs q ∧ AllocWr x.S x.W x.m0 bs q := ⟨.inr (.inr (.inl h)), .inr (.inl h)⟩

/-- So is a byte of a block that it holds. -/
theorem ownBlk {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hb : b ∈ bs) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    AllocRd x.S x.R x.W x.m0 bs q ∧ AllocWr x.S x.W x.m0 bs q :=
  ⟨.inr (.inr (.inr (.inr ⟨b, hb, h⟩))), .inr (.inr ⟨b, hb, h⟩)⟩

/-- So is a byte of its blocks of the extent. -/
theorem Ok.ownExt (hx : Ok x) {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : x.Mine q) :
    AllocRd x.S x.R x.W x.m0 bs q ∧ AllocWr x.S x.W x.m0 bs q := ⟨.inr (.inl (hx.extW q h)), .inl (hx.extW q h)⟩

/-- `memcpy`'s GOT slot is the claim's to read. -/
theorem ownMemcpy {bs : List (BitVec 64 × Nat)} {i : Nat} (hi : i < 8) :
    AllocRd x.S x.R x.W x.m0 bs (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
  .inr (.inr (.inr (.inl ⟨"memcpy", by decide, by decide, inRange_ofNat hi (by decide)⟩)))

/-- The frame's bytes are on the claim's stack. -/
theorem Ok.frS (hx : Ok x) {i : Nat} (hi : i < 1408) : scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := by
  rw [← fr_add]; exact (hx.frameByte (i := i + 8) (by omega)).2.1

/-- `memcpy`'s GOT slot at a cut. -/
theorem Ok.memcpyAt (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64) (hH : ∀ a, H g a → InRange x.ext (extBytes x) a) :
    WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat :=
  (hx.got.1 "memcpy" (by decide)).1.of_agree fun i hi ↦ hx.sameAt hA hrs hd h20 hH
    (fun h ↦ hx.gotOffStack (l := "memcpy") (by decide) hi h rfl) (fun h ↦ h (ownMemcpy hi))
    (fun h ↦ hx.extGot _ h "memcpy" (by decide) i hi (Tramp.inRange_one.mpr rfl)) ((hx.got.1 "memcpy" (by decide)).1.1 i hi)

/-- **What the claim's blocks hold survives a call of the allocator**, which knows the blocks `bs'`. -/
theorem Ok.keepBlk (hx : Ok x) {bs bs' : List (BitVec 64 × Nat)} (hh : x.Held bs) {st1 st2 : MachineState} (hrsp : rspOf st1.data = x.fr - 8#64)
    (hq : CallBack x.S x.S' x.R x.W x.m0 bs' (fun _ ↦ False) st1 st2) {b : BitVec 64 × Nat} (hb : b ∈ bs) (hb' : b ∈ bs') {i : Nat}
    (hi : i < b.2) : st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  hq.mem _ (ownBlk hb' (Run.inRange_add hi)).1 (fun hs ↦ (hx.blockOff (hh.1 b hb i hi)).2.2.2 (hx.callee_out hrsp hs).1) id

/-- **A run of the claim's segment changes only what the claim may write.** -/
theorem ran {bs : List (BitVec 64 × Nat)} {Q : MachineState → Prop} (h : Eventually (x.tr bs) Q st) :
    Eventually (x.tr bs) (fun st' ↦ Q st' ∧ x.Ran bs st st') st := run_kept h

end

end

end ProverAsm.Witness.X64.Tramp.Fc
