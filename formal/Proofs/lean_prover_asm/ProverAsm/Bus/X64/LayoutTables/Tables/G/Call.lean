module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols
import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc

/-!
# `tables`' phase G: a call into the runtime from a cut

The facts every runtime call of G shares, the callee entered at the frame's base:

- `GFacts.leaf`: a leaf that writes the frame and the blocks it is filling (`pad`), no record, keeps `GFacts`;
- `labG_mine`, `rc_miss`: a cut's regions are the caller's bytes or lie in the live blocks, so a runtime call's
  footprint (the runtime's memory, its scratch stack, what was not data memory) misses them;
- `ro_of_buf`: a read-only table of the entry is read-only for a callee;
- `g_call`: a call whose contract hands out new blocks (`NewBlocks`) and writes a record of 24 bytes on the frame,
  which the runtime does not take (`NotOwned`), from a cut to the next: `GFacts` at the next cut with the new
  record.

`g_callG`, `g_mallocR` and `g_blk` are `Recs`' `held_call`, `held_malloc` and `held_blkG` at a cut of G, a `Recs`
cut with a frame of 2064 bytes and 10 regions of its own (`regsOkG`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (NotOwned)

set_option Elab.async false

@[expose] public section

/-- **The result's buffer's bytes are in the blocks**, once it is there (`rbSize`). -/
theorem GRecs.rb_born {r : GRecs} {g : Nat → BitVec 64} {X : List (BitVec 64 × Nat)} {i : Nat}
    (hi : i < rbSize r.buf) : InRegions (r.rb g ++ X) (g 22 + BitVec.ofNat 64 i) := by
  cases hb : r.buf
  · rw [hb] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · have hm : (g 22, 624) ∈ r.rb g := by simp only [GRecs.rb, hb, ite_true, List.mem_singleton]
    have hi' : i < 624 := by rw [hb] at hi; exact hi
    exact ⟨(g 22, 624), List.mem_append_left _ hm, inRange_add hi'⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- A cut's facts restated: only their instance at the cut's ghosts counts. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.reP [Host] {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st) (h : P' g st.data) :
    At2 k m0 fsz Out H c P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

/-! ## The regions of a cut of G -/

/-- **A label region of G is the caller's**: `E::ONE` (a constant of `TablesPre`), `.LCPI1172_22` and
`.Lanon….106` (tables of `tablesRodata`). -/
theorem labG_mine (hpre : TablesPre rt S σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : c.labels = labsG)
    {buf : Bool} (hr : c.rs.take 10 = rsGb buf) {r : Nat} (h7 : 7 ≤ r) (h10 : r < 10) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hT : Statement.TablesAt m0 S tablesRodata := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodata, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hreg : (c.regions g)[r]? = ((rsGb buf)[r]?).map fun p => (g p.1, p.2) := by
    rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr, List.getElem?_append_left (by simp [rsGb]; omega)]
  have hlab : ∀ l, labsG.lookup l = some r → b = (Kraken.label! l).toBitVec := fun l hlk => by
    have := hA.m.labels l r (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
    rwa [Env.base_eq (show (c.envAt k g st.data).regions[r]? = some (b, n) from hb)] at this
  have htab : ∀ t ∈ tablesRodata, b = (Kraken.label! t.1).toBitVec → n = t.2.length →
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun t ht hb' hn i hi => by
    subst hb' hn
    obtain ⟨-, ⟨hmap, hnw, hap⟩, -⟩ := hT t ht
    exact mine_of_region hpre hmap ⟨hnw, hap⟩ (hTo t ht) hi
  obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
  · obtain ⟨rfl, rfl⟩ : b = g 45 ∧ n = 24 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 45, 24) = some (b, n))).symm
    have hb' := hlab oneLabel rfl
    obtain ⟨hes, hoff, -, hown⟩ := hpre.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
    intro i hi
    rw [hb']
    exact mine_of_region hpre (esAt_mapped hes) hoff hown hi
  · obtain ⟨rfl, rfl⟩ : b = g 46 ∧ n = 32 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 46, 32) = some (b, n))).symm
    exact htab (constLabel, wordsLE [0, 0, 8, 0]) (by decide) (hlab constLabel rfl) rfl
  · obtain ⟨rfl, rfl⟩ : b = g 47 ∧ n = 24 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 47, 24) = some (b, n))).symm
    exact htab (eightLabel, wordsLE [8, 0, 0]) (by decide) (hlab eightLabel rfl) rfl

/-- The regions of a cut of G that are not born: phase H's first six and the three label regions. -/
def BornG (c : Cut2) : Bool :=
  (List.range c.rs.length).all fun r => c.born.contains r || decide (r < 6) || (decide (7 ≤ r) && decide (r < 10))

/-- **A runtime call's footprint misses a cut's regions**, the callee entered at the frame's base: the born
regions lie in the live blocks `L`, which the function allocated; the others are the caller's. -/
theorem rc_miss (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hl : c.labels = labsG) {buf : Bool}
    (hr : c.rs.take 10 = rsGb buf) (hbn : BornG c = true) {σ : RtState} {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk : Kept st.data.dmem d1.dmem) {L : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ L, x ∈ σ.live) (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbl : ∀ j ∈ c.born, ∀ b n, (c.regions g)[j]? = some (b, n) → ∀ i < n, InRegions L (b + BitVec.ofNat 64 i))
    (r : Nat) (b : BitVec 64) (n : Nat) (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (i : Nat)
    (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  have hS : 2064 ≤ S := by omega
  have hb' : (c.regions g)[r]? = some (b, n) := hb
  have hmap : (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome := hk _ (hA.wf.mapped r b n hb i hi)
  have hnone : ¬(d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone := fun h => by
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  have hmine : Mine σ0 S m0 (b + BitVec.ofNat 64 i) →
      ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
        (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := fun hm h => by
    rcases h with h | h | h
    · exact hm.not_own hrt h
    · exact (callee_out hpre hSr hrsp h).2 hm rfl
    · exact hnone h
  by_cases hrb : r ∈ c.born
  · obtain ⟨x, hx, hxp⟩ := hbl r hrb b n hb' i hi
    obtain ⟨-, hst⟩ := blk_safe (S := S) hpre hnb ⟨x, hx, hxp⟩
    rintro (h | h | h)
    · exact (safe_live hrt (hL x hx) hxp).1 h
    · exact hst (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    · exact hnone h
  · have hlt := regions_lt (B := c.toCut) hb'
    have := List.all_eq_true.mp hbn r (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
    rcases this with (h | h) | ⟨h7, h10⟩
    · exact absurd h hrb
    · exact hmine (reg_mine hpre hS hA hc h hb i hi)
    · exact hmine (labG_mine hpre hA hl hr h7 h10 hb' i hi)

/-! ## A leaf -/

/-- **G's facts across a leaf, the records rebuilt** (`hT`): a leaf that writes the frame and the blocks it is
filling (`pad`) leaves the records' blocks alone; from the records `r` at the cut and that agreement, `hT` gives the
records `r'` after the leaf, the blocks being filled `pad'`, the same blocks in all. -/
theorem GFacts.leafWith (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hpad : PadOk pad') (hcG : r'.cl = r.cl) (hbG : r'.buf = r.buf)
    (hT : ∀ s, GAt r st.data.dmem (fr0 m0) s → Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem (fr0 m0) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    GFacts rt σ0 m0 n r' pad' g d1 := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ (r.rb g ++ s.blocks r), NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  -- a byte the leaf writes: a frame byte, or a byte of `pad`
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (Mine σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a :=
    fun h => (hlim h).imp (fun h => ⟨(frame_write hpre hS hA hc h).1, (frame_write hpre hS hA hc h).2.2⟩) id
  -- which misses the records' blocks
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (r.rb g ++ s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨hm', -⟩ | ⟨x, hx, hxa⟩
    · exact (blk_safe (S := S) hpre (L := pad ++ (r.rb g ++ s.blocks r)) hnb
        (by obtain ⟨y, hy, hya⟩ := hin; exact ⟨y, List.mem_append_right _ hy, hya⟩)).1 hm'
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  obtain ⟨s', hat', hp⟩ := hT s hat fun p hp => hs1 p fun h => hmiss h (by
    obtain ⟨y, hy, hya⟩ := hp; exact ⟨y, List.mem_append_right _ hy, hya⟩)
  have hall : (pad' ++ (r'.rb g ++ s'.blocks r')).Perm (pad ++ (r.rb g ++ s.blocks r)) :=
    List.perm_iff_count.mpr fun a => by
      have := hp.count_eq a
      simp only [List.count_append, GRecs.rb_of hbG] at this ⊢
      omega
  refine ⟨⟨hm.df.trans hdf, by rw [hbG, hcG]; exact hP, σ, s', RtOk.write hrt hs1 hk1 fun a ha => ?_,
    hperm.trans (hall.append_right σ0.live).symm, fun x hx => (hnb x (hall.mem_iff.mp hx)).kept hk1, hat'⟩, hpad⟩
  rcases hW ha with ⟨hm', hg⟩ | ⟨x, hx, hxa⟩
  · exact ⟨hm'.not_own hrt, hg⟩
  · exact safe_live hrt (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx))) hxa

/-- **G's facts across a leaf** that writes the frame and the blocks it is filling (`pad`), and leaves the
records' frame bytes alone. -/
theorem GFacts.leaf (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) :
    GFacts rt σ0 m0 n r pad g d1 :=
  GFacts.leafWith hpre hS hA hc hm hw hlim hA.p.2 rfl rfl fun s hat hag => ⟨s, hat.move hag fun q hq =>
    untouched_same hm (frame_region hA hc) (hrec2 q hq) (List.all_eq_true.mp hun q hq), .refl _⟩

/-! ## Read-only tables -/

/-- **A table of the entry is read-only for a callee** entered at the frame's base: data memory, off its stack,
none of it the runtime's, apart from the frame's bytes from 8 on. -/
theorem ro_of_buf (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem) {b : BitVec 64} {n : Nat}
    (hbuf : Statement.BufAt m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i)) :
    Mapped d1.dmem b n ∧ OffStack d1 Sr b n ∧ (∀ i < n, ¬σ.own (off b i)) ∧
      ∀ o l, 8 ≤ o → o < 2072 → o + l ≤ 2072 → Apart b n (fr0 m0 + BitVec.ofNat 64 o) l := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hmap, hnw, hap⟩ := hbuf
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  unfold Apart Statement.stackOf at hap
  rw [rsp_sub hS0] at hap
  unfold NoWrap at hnw
  refine ⟨fun i hi => hk0 _ (hmap i hi), ⟨hnw, ?_⟩, fun i hi ho => ?_, fun o l ho ho' hol => ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by omega), hfr]
    omega
  · rcases hrt.2 _ ho with h | h
    · exact hown i hi h
    · have := hmap i hi
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · unfold Apart
    rw [frame_off hpre hS (by omega)]
    omega

/-- **The frame's `l` bytes at `o` as a callee's result**: off its stack, not the runtime's, apart from the GOT
slots. -/
theorem frame_regions (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) {o l : Nat} (ho : 8 ≤ o) (ho' : o + l ≤ 2064) :
    Regions σ d1 Sr [(fr0 m0 + BitVec.ofNat 64 o, l)] := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  refine ⟨fun q hq => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hq
  subst hq
  refine ⟨⟨by unfold NoWrap; rw [frame_off hpre hS (by omega)]; omega, ?_⟩, fun i hi => ?_, ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by omega), hfr, frame_off hpre hS (by omega)]
    omega
  · rw [off, addr_add]
    exact (frame_mine hpre hS (by omega)).not_own hrt
  · intro lb hl t ht hin
    rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hin
    exact (frame_byte hpre hS (a := gotAddr lb + BitVec.ofNat 64 t) (by omega) (by omega)).2.2 lb hl t ht rfl

/-! ## A call that hands out blocks and writes a record on the frame -/

/-- A byte of the frame's 24 bytes at `o` (as the callee's result). -/
theorem frame_res (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {o : Nat} (ho' : o + 24 ≤ 2064) {a : BitVec 64}
    (h : InRange (fr0 m0 + BitVec.ofNat 64 o) 24 a) :
    (rspOf m0).toNat - 2064 + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + o + 24 := by
  rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; obtain ⟨h0, h1⟩ := stack_facts hpre; omega),
    frame_off hpre hS (by omega)] at h
  exact h

/-- The label region `.LCPI1172_22`'s base at a cut of G. -/
theorem g46_label {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : c.labels = labsG) {buf : Bool}
    (hr : c.rs.take 10 = rsGb buf) : g 46 = (Kraken.label! constLabel).toBitVec := by
  have := hA.m.labels constLabel 8 (by
    show c.S.labels.lookup constLabel = some 8
    simp only [Cut2.S, init]
    rw [hl]
    rfl)
  rwa [Env.base_eq (show (c.envAt k g st.data).regions[8]? = some (g 46, 32) by
    show (c.regions g)[8]? = _
    rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr]
    rfl)] at this

/-- **The stage across a runtime call** entered at the frame's base, which may write the caller's bytes `G` and
does not take them: the runtime's state; the blocks `L` the function allocated, kept and still new; the frame's
bytes outside `G`. -/
theorem stage_post (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ σ' : RtState} {d1 d2 : MachineData}
    {G : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem)
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hGm : ∀ a, G a → Mine σ0 S m0 a) (hno : ∀ a, G a → ¬σ'.own a)
    {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) :
    RtOk rt σ0 m0 σ' d2 ∧ (∀ x ∈ L, NewBlk σ0 m0 σ' d2 x.1 x.2) ∧ Agree d1.dmem d2.dmem L ∧
      ∀ o l, o + l ≤ 2072 → (∀ i < l, ¬G (off (fr0 m0) o + BitVec.ofNat 64 i)) →
        Same d1.dmem d2.dmem (off (fr0 m0) o) (off (fr0 m0) o) l := by
  have hS : 2064 ≤ S := by omega
  have hown' : ∀ a, σ'.own a → σ.own a ∨ (d1.dmem.get? a).isNone := fun a h => by
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h (hno a h')
  refine ⟨⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, fun x hx => (hnb x hx).step hpost.1.2 hown',
    fun p hp => hpost.2.2.2.1 p fun h => ?_, fun o l hol hG i hi => hpost.2.2.2.1 _ fun h => ?_⟩
  · rcases hown' a h with h | h
    · exact hrt.2 a h
    · exact .inr (unm_of_kept hk0 h)
  · obtain ⟨-, hno', hnm, hsome⟩ := newBlk_byte (S := S) hnb hp
    obtain ⟨-, hst⟩ := blk_safe (S := S) hpre hnb hp
    rcases h with h | h | h | h
    · exact hno' h
    · exact hst (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    · exact hnm (hGm p h)
    · rw [Option.isNone_iff_eq_none.mp h] at hsome
      cases hsome
  · have hmine : Mine σ0 S m0 (off (fr0 m0) o + BitVec.ofNat 64 i) := by
      rw [off, addr_add]
      exact frame_mine hpre hS (by omega)
    rcases h with h | h | h | h
    · exact hmine.not_own hrt h
    · exact (callee_out hpre hSr hrsp h).2 hmine rfl
    · exact hG i hi h
    · have := hk0 _ hmine.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

omit [Host] in
/-- A cut of G has the ten regions `rsG` first. -/
theorem len10 {A : Cut2} {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) : 10 ≤ A.rs.length := by
  have h := congrArg List.length hAr
  rw [List.length_take] at h
  have : (rsGb buf).length = 10 := rfl
  omega

/-- **A block of the live ones is new** where each byte was the runtime's at the entry or not data memory then. -/
theorem newBlk_live {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {x : BitVec 64 × Nat}
    (hx : x ∈ σ.live)
    (h0 : ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i)) :
    NewBlk σ0 m0 σ d x.1 x.2 :=
  ⟨(hrt.1.2.1.2.2 x hx).1, (hrt.1.2.1.2.2 x hx).2.1, fun i hi => ⟨h0 i hi, hrt.1.2.1.1 x hx i hi⟩⟩

/-- **After a runtime call from a cut `A` of G to `B`**, the callee entered at the frame's base and writing the
caller's bytes `G` within `clim`; `B` has `A`'s first `p` regions, the others (born, in the blocks `L`) dropped:
the call's effect on `A`'s regions and `B`'s facts but its own. -/
theorem g_after (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = A.rs.take p)
    (hAl : A.labels = labsG)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem)
    (hrsp1 : rspOf d1 = fr0 m0) {σ σ' : RtState} {G : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1)
    (hpost : RtPost rt Sr σ σ' G d1 d2) {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ L, x ∈ σ.live)
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbl : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz, InRegions L (b + BitVec.ofNat 64 i))
    {X : BitVec 64 → Prop} (hX0 : ∀ a, X a → σ0.own a ∨ Unm m0 a)
    (hXr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬X (b + BitVec.ofNat 64 i))
    {clim : List (Nat × Nat × Nat)} (hGc : ∀ a, G a → InLim (A.envAt k g st.data) clim a ∨ X a)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim : List (Nat × Nat × Nat)}
    (hcv : (A.dirty ++ lim ++ clim).all (coveredP σs (exOf res []) A B p) = true)
    (h17 : gC σs res [] (A.envAt k g st.data) d2 17 = g 17) (h46 : gC σs res [] (A.envAt k g st.data) d2 46 = g 46) :
    CallEff (A.envAt k g st.data) (Out σ0 S m0) m0 B (gC σs res [] (A.envAt k g st.data) d2) p clim
        (fun a => σ.own a ∨ scratch d1 Sr a ∨ (d1.dmem.get? a).isNone ∨ X a) d1 d2 ∧
      Fresh2 m0 d2 (Out σ0 S m0) B (gC σs res [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σs res [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σs res [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res [] (A.envAt k g st.data) d2) d2)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ Hp σ0 m0 g a →
        InLim (B.envAt k (gC σs res [] (A.envAt k g st.data) d2) d2) B.dirty a ∨
          Hp σ0 m0 (gC σs res [] (A.envAt k g st.data) d2) a ∨ Out σ0 S m0 a ∨ Unm m0 a) := by
  have hS : 2064 ≤ S := by omega
  have hk0 : Kept m0.dmem d1.dmem := hA.kept.trans hk1
  have hbd := alignedG_ok (k := k) (d := d2) hpre hS hB0
    (by rw [hBr, List.take_take, Nat.min_eq_left hp10]; exact hAr) (h17.trans (base0 hA hA0).1)
    (h46.trans (g46_label hA hAl hAr))
  refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_,
      fun r b n hb i hi h => by
        have hmiss := rc_miss hpre hSr hA hA0 hAl hAr hbn hrt hrsp1 hk1 hL hnb hbl r b n hb i hi
        rcases h with h | h | h | h
        exacts [hmiss (.inl h), hmiss (.inr (.inl h)), hmiss (.inr (.inr h)), hXr r b n hb i hi h],
      hpost.1.2, hpost.1.1⟩,
    fresh2_none (by rw [hBr]; exact List.length_take_le _ _), (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact hbd), fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h))⟩
  rotate_left 2
  · -- a range `B` keeps, or one of a dropped region: a byte of a block the function allocated
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
    rcases hcq with ⟨hpq, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hlt := regions_lt (B := A.toCut) hb'
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      have hborn : q.1 ∈ A.born := by
        have := List.all_eq_true.mp hbn q.1 (List.mem_range.mpr hlt)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
        rcases this with (h | h) | ⟨-, h⟩
        · exact h
        · omega
        · omega
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact .inr (.inl (newBlk_byte (S := S) hnb (hbl q.1 hborn b sz hb' i hi)).1)
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact (hGc a h).elim .inl fun h => .inr (.inl (.inr (.inr (.inr h))))
    · exact .inr (.inl (.inr (.inr (.inl h))))
  · rcases h with h | h | h | h
    · exact (hrt.2 a h).imp_left .inl
    · exact .inl (callee_out hpre hSr hrsp1 h).1
    · exact .inr (unm_of_kept hk0 h)
    · exact (hX0 a h).imp_left .inl

omit [Host] in
/-- The ghosts `GP` reads, kept by a call. -/
theorem GP.keep {b : Bool} {cl : List Nat} {n : Nat} {g g' : Nat → BitVec 64} (h : GP b cl n g)
    (hg : ∀ j, (j = 22 ∨ (31 ≤ j ∧ j < 31 + n)) → g' j = g j) : GP b cl n g' :=
  ⟨by unfold ResultBuf; rw [hg 22 (.inl rfl)]; exact h.1, fun i hi => by
    rw [hg (31 + i) (.inr ⟨by omega, by omega⟩)]; exact h.2 i hi⟩

/-! ## G's cuts as `Recs`' -/

omit [Host] in
/-- A range of `coveredP` past `p` is one past `N ≤ p`. -/
private theorem coveredP_mono {σs : List (Nat × Sym)} {ex : List Nat} {A B : Cut2} {N p : Nat} (h : N ≤ p)
    {lim : List (Nat × Nat × Nat)} (hcv : lim.all (coveredP σs ex A B p) = true) :
    lim.all (coveredP σs ex A B N) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  have := List.all_eq_true.mp hcv q hq
  simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact this.imp_left fun h' => ⟨by omega, h'.2⟩

omit [Host] in
/-- `tables`' outer memory is `Term`'s, of the frame of 2064 bytes and no other region. -/
private theorem out_term : Out σ0 S m0 = Term.Out 2064 [] σ0 S m0 := by
  funext a
  exact propext ⟨fun h => h.imp_right .inl, fun h => h.imp_right fun h => h.elim id fun h =>
    (Term.not_inRegions_nil h).elim⟩

/-- The frame's context from `tables`' precondition. -/
private theorem ctx_term (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) : Term.Ctx 2064 S [] σ0 m0 :=
  Term.Ctx.of_pre (pre_rt hpre) hS fun _ h => (Term.not_inRegions_nil h).elim

/-- A GOT slot's 8 bytes: data memory, off the stack, none of them the runtime's. -/
private theorem got_region (hpre : TablesPre rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) :
    Mapped m0.dmem (gotAddr l) 8 ∧ OffStack m0 S (gotAddr l) 8 ∧ ∀ i < 8, ¬σ0.own (off (gotAddr l) i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hgs := (pre_rt hpre).2.2.2.2.1
  have hgo := (pre_rt hpre).2.2.2.2.2
  obtain ⟨-, hnw, hown⟩ := hgs.1 l hl
  refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi => hown i hi⟩
  unfold NoWrap at hnw
  exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
    rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)

/-- **The regions every cut has but the frame are the function's to read**, `Term`'s `Mine`. -/
private theorem reg_tmine (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {i : Nat} (hi0 : 0 < i) (hi : i < 6) {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[i]? = some (b, n)) : ∀ j < n, Term.Mine [] σ0 S m0 (b + BitVec.ofNat 64 j) := by
  have hC := ctx_term hpre hS
  obtain ⟨-, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have h' : (c.envAt k g st.data).regions[i]? = some (b, n) := h
  rw [region_get hc hi] at h'
  have hgot : ∀ l ∈ runtimeSyms, b = gotAddr l → n = 8 → ∀ j < n, Term.Mine [] σ0 S m0 (b + BitVec.ofNat 64 j) :=
    fun l hl hb hn j hj => by
      subst hb hn
      obtain ⟨hmap, hoff, hown⟩ := got_region hpre hl
      exact Term.mine_of_region hC hmap hoff hown (fun _ _ => Term.not_inRegions_nil) hj
  match i, hi0, hi with
  | 1, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rw [h5]
    obtain ⟨-, -, hmap, ⟨hall, -⟩, -⟩ := pre_parts hpre
    obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) (by simp)
    exact fun j hj => Term.mine_of_region hC hmap hoff hown (fun _ _ => Term.not_inRegions_nil) hj
  | 2, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'
    exact hgot "malloc" (by simp [runtimeSyms]) (h'.1.symm.trans h18) h'.2.symm
  | 3, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'
    exact hgot "free" (by simp [runtimeSyms]) (h'.1.symm.trans h19) h'.2.symm
  | 4, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'
    exact hgot "memcpy" (by simp [runtimeSyms]) (h'.1.symm.trans h20) h'.2.symm
  | 5, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'
    exact hgot "memset" (by simp [runtimeSyms]) (h'.1.symm.trans h21) h'.2.symm

/-- **A label region of G is the function's to read**, `Term`'s `Mine`. -/
private theorem labG_tmine (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hl : c.labels = labsG) {buf : Bool} (hr : c.rs.take 10 = rsGb buf) {r : Nat}
    (h7 : 7 ≤ r) (h10 : r < 10) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    ∀ i < n, Term.Mine [] σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hC := ctx_term hpre hS
  have hT : Statement.TablesAt m0 S tablesRodata := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodata, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hreg : (c.regions g)[r]? = ((rsGb buf)[r]?).map fun p => (g p.1, p.2) := by
    rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr, List.getElem?_append_left (by simp [rsGb]; omega)]
  have hlab : ∀ l, labsG.lookup l = some r → b = (Kraken.label! l).toBitVec := fun l hlk => by
    have := hA.m.labels l r (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
    rwa [Env.base_eq (show (c.envAt k g st.data).regions[r]? = some (b, n) from hb)] at this
  have htab : ∀ t ∈ tablesRodata, b = (Kraken.label! t.1).toBitVec → n = t.2.length →
      ∀ i < n, Term.Mine [] σ0 S m0 (b + BitVec.ofNat 64 i) := fun t ht hb' hn i hi => by
    subst hb' hn
    obtain ⟨-, ⟨hmap, hnw, hap⟩, -⟩ := hT t ht
    exact Term.mine_of_region hC hmap ⟨hnw, hap⟩ (hTo t ht) (fun _ _ => Term.not_inRegions_nil) hi
  obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
  · obtain ⟨rfl, rfl⟩ : b = g 45 ∧ n = 24 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 45, 24) = some (b, n))).symm
    have hb' := hlab oneLabel rfl
    obtain ⟨hes, hoff, -, hown⟩ := hpre.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
    intro i hi
    rw [hb']
    exact Term.mine_of_region hC (esAt_mapped hes) hoff hown (fun _ _ => Term.not_inRegions_nil) hi
  · obtain ⟨rfl, rfl⟩ : b = g 46 ∧ n = 32 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 46, 32) = some (b, n))).symm
    exact htab (constLabel, wordsLE [0, 0, 8, 0]) (by decide) (hlab constLabel rfl) rfl
  · obtain ⟨rfl, rfl⟩ : b = g 47 ∧ n = 24 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 47, 24) = some (b, n))).symm
    exact htab (eightLabel, wordsLE [8, 0, 0]) (by decide) (hlab eightLabel rfl) rfl

/-- **A cut of G is a `Recs` cut** with `N = 10`: its frame, and its regions below 10 not born the function's to
read. -/
private theorem regsOkG (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hl : c.labels = labsG) {buf : Bool}
    (hr : c.rs.take 10 = rsGb buf) (hbn : BornG c = true) : Recs.RegsOk 2064 10 σ0 S m0 c g := by
  refine ⟨frame_region (d := st.data) hA hc, fun i b n hi0 hi10 hib hb => ?_⟩
  have hlt := regions_lt (B := c.toCut) hb
  have := List.all_eq_true.mp hbn i (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
  rcases this with (h | h) | ⟨h7, -⟩
  · exact absurd h hib
  · exact reg_tmine hpre hS hA hc hi0 h hb
  · exact labG_tmine hpre hS hA hl hr h7 hi10 hb

omit [Host] in
/-- **A cut of G's born regions as `Recs.BlkIn`**: its regions from 10 on are born (`BornG`). -/
private theorem blkIn_of {A : Cut2} (hbn : BornG A = true) {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)}
    (hbl : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz, InRegions L (b + BitVec.ofNat 64 i)) :
    Recs.BlkIn 10 A g L := fun j hj b sz hb => by
  have hborn : j ∈ A.born := by
    rcases hj with hj | hj
    · have := List.all_eq_true.mp hbn j (List.mem_range.mpr (regions_lt (B := A.toCut) hb))
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      rcases this with (h | h) | ⟨-, h⟩
      · exact h
      · omega
      · omega
    · exact hj
  exact ⟨hborn, hbl j hborn b sz hb⟩

omit [Host] in
/-- The result's buffer, once it is there, a block `PadOk` admits. -/
private theorem rb_padOk {r : GRecs} {cl : List Nat} {n : Nat} {g : Nat → BitVec 64} (h : GP r.buf cl n g) :
    PadOk (r.rb g) := by
  cases hb : r.buf
  · simp [GRecs.rb, hb, PadOk]
  · have h1 := h.1
    simp only [hb, ite_true] at h1
    simp only [GRecs.rb, hb, ite_true, PadOk, List.mem_singleton, forall_eq]
    exact h1

omit [Host] in
/-- A new block moved before the result's buffer. -/
private theorem perm_rb {pad rb : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} :
    (pad ++ rb ++ [x]).Perm (pad ++ [x] ++ rb) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left pad List.perm_append_comm

/-- **G's facts as `Recs`' facts**: the blocks `L` the code is filling those of `pad` and the result's buffer. -/
private theorem GFacts.heldP {n : Nat} {r : GRecs} {pad L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} {Q : (Nat → BitVec 64) → Prop} (hL : L.Perm (pad ++ r.rb g))
    (h : GFacts rt σ0 m0 n r pad g d) (hQ : Q g) :
    Recs.Held rt σ0 m0 2064 (fun g => GP r.buf r.cl n g ∧ Q g) r L g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpk⟩ := h
  have hL' : (L ++ s.blocks r).Perm (pad ++ (r.rb g ++ s.blocks r)) := by
    rw [← List.append_assoc]
    exact hL.append_right _
  refine ⟨hdf, ⟨hP, hQ⟩, fun x hx => ?_, σ, s, hrt, hperm.trans (hL'.append_right _).symm,
    fun x hx => hnb x (hL'.mem_iff.mp hx), hat⟩
  rcases List.mem_append.mp (hL.mem_iff.mp hx) with hx | hx
  · exact hpk x hx
  · exact rb_padOk hP x hx

/-- **`Recs`' facts as G's**: the blocks `L` the code is filling those of `pad` and the result's buffer. -/
private theorem held_gFacts {n : Nat} {r : GRecs} {pad L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} {Q : (Nat → BitVec 64) → Prop} (hL : L.Perm (pad ++ r.rb g))
    (h : Recs.Held rt σ0 m0 2064 (fun g => GP r.buf r.cl n g ∧ Q g) r L g d) :
    GFacts rt σ0 m0 n r pad g d ∧ Q g := by
  obtain ⟨hdf, ⟨hP, hQ⟩, hpk, σ, s, hrt, hperm, hnb, hat⟩ := h
  have hL' : (L ++ s.blocks r).Perm (pad ++ (r.rb g ++ s.blocks r)) := by
    rw [← List.append_assoc]
    exact hL.append_right _
  exact ⟨⟨⟨hdf, hP, σ, s, hrt, hperm.trans (hL'.append_right _), fun x hx => hnb x (hL'.mem_iff.mpr hx), hat⟩,
    fun x hx => hpk x (hL.mem_iff.mpr (List.mem_append_left _ hx))⟩, hQ⟩

/-- **`Recs`' facts after a `malloc` as G's.** -/
private theorem hMal_gMal {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j sz : Nat} {g : Nat → BitVec 64}
    {d : MachineData} {Q : (Nat → BitVec 64) → Prop}
    (h : Recs.HMal rt σ0 m0 2064 (fun g => GP r.buf r.cl n g ∧ Q g) r (pad ++ r.rb g) j sz g d) :
    GMal rt σ0 m0 n r pad j sz g d ∧ Q g := by
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
  · exact (held_gFacts (.refl _) h).imp_left fun h => .inl ⟨h0, h⟩
  · exact (held_gFacts perm_rb h).imp_left fun h' => .inr ⟨h0, (h.2.2.1 (g j, sz) (by simp)).2, h'⟩

/-- **A call into the runtime from a cut `A` of G to `B`**, the callee entered at the frame's base. For the records
`s` before (`r`), the instance names those the call keeps (`rk`, their memory `sk`) and the blocks of the others,
which the call takes (`gone`). The contract (`Pc`, `Qc`, for each runtime state) writes the caller's bytes `G`: the
frame's ranges `ws` and bytes of `gone`; it owns none of them but `gone`'s, swaps `gone` for the blocks `bs` it
hands out (`SwapLive`, up to blocks `X` it keeps in both), and leaves the records `r'` (the instance's `hQ` builds
them from `rk` and the blocks `Y` of the other records, which the call neither takes nor writes). `B` keeps `A`'s
first `p` regions, the others born in the blocks the code is filling. `GFacts` at `B`, with the ghosts the call
keeps. -/
theorem g_callG {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : A.labels = labsG) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r rk r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → Kept m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∃ sk gone Y, GAt rk st1.data.dmem (fr0 m0) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧
      (∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
        ∀ i < sz, InRegions (padF g ++ (r.rb g ++ (Y ++ sk.blocks rk))) (b + BitVec.ofNat 64 i)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPost rt Sr σ σ' G st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) ∨ InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem (fr0 m0) sk →
          ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  have hA' : At2 k m0 2064 (Term.Out 2064 [] σ0 S m0) (Term.Hp σ0 m0) A P0 g st := by
    rw [← out_term]
    exact hA
  have hP : GP r.buf r.cl n g := hF.1.2.1
  refine Eventually.mono (Recs.held_call (l := l) (r := r) (rk := rk) (r' := r') (Pc := Pc) (Qc := Qc) hspec
    (ctx_term hpre hS) (Sr := Sr) (N := 10) (by omega) (p := p) (by rw [hBr]; exact List.length_take_le _ _) hBal
    hA' (regsOkG hpre hS hA hA0 hAl hAr hbn) hm hpc (hF.heldP (Q := fun _ => True) (.refl _) trivial)
    (σs := σs) (res := res) (resM := []) (ws := ws) (fun w hw => by have := hws w hw; omega) hok
    (coveredP_mono hp10 hcv) hrsp hrec hrec2 (fun d2 q hq => by
      rw [hBb] at hq
      exact alignedG_ok (k := k) (d := d2) hpre hS hB0
        (by rw [hBr, List.take_take, Nat.min_eq_left hp10]; exact hAr)
        ((hg d2 17 (by omega)).trans (base0 hA hA0).1) ((hg d2 46 (by omega)).trans (g46_label hA hAl hAr)) q hq)
    (padF := fun g' => padF g' ++ r'.rb g')
    (fun d2 => by rw [hpad d2, GRecs.rb_of hbG, GRecs.rb_eq (hg d2 22 (by omega))])
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => hPc σ s hrt (by simpa only [List.append_assoc] using hperm)
      (fun x hx => hnb x (by simpa only [List.append_assoc] using hx)) hat hrsp1 hk0 hdf)
    (fun s hat => by
      obtain ⟨sk, gone, Y, h1, h2, h3, h4⟩ := hQ s hat
      exact ⟨sk, gone, Y, h1, h2, blkIn_of hbn fun j hj b sz hb i hi => by
        simpa only [List.append_assoc] using h3 j hj b sz hb i hi, h4⟩)
    (Q := fun g' => GP r'.buf r'.cl n g' ∧ Q g')
    (fun d2 => ⟨by rw [hbG, hcG]; exact hP.keep fun j hj => hg d2 j (by omega), hQg d2⟩))
    fun st2 h => h.imp_right fun ⟨g', hB⟩ => ⟨g', by
      have := hB.reP (P' := fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') (held_gFacts (.refl _) hB.p)
      rw [← out_term] at this
      exact this⟩

/-- **A call that hands out blocks and writes a record of 24 bytes on the frame**, RDI pointing to it, which the
runtime does not take: `g_callG` taking no record. -/
theorem g_call {l : Label} {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecOrStop (Kraken.label! l) (Pc σ) (Qc σ)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : A.labels = labsG) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {o : Nat} (ho' : o + 24 ≤ 2064)
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res [] A B p Sy lim [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP σs (exOf res []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s →
      rspOf st1.data = fr0 m0 → Kept m0.dmem st1.data.dmem → st1.data.df = false →
      reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o → Pc σ st1.data)
    (hQ : ∀ σ s d2, Qc σ st1.data d2 → ∃ σ' bs,
      RtPost rt Sr σ σ' (InRange (reg st1.data .rdi) 24) st1.data d2 ∧ NotOwned σ' [(reg st1.data .rdi, 24)] ∧
      NewBlocks Sr σ σ' st1.data d2 bs ∧ d2.df = false ∧
      (GAt r d2.dmem (fr0 m0) s → ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ s.blocks r)))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  refine g_callG (rk := r) (r' := r') (ws := [(o, 24)]) (Pc := fun σ _ => Pc σ) (Qc := fun σ _ => Qc σ)
    (fun σ _ => hspec σ) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF (by simpa using ho') hok hcv
    hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrec q hq) hrec2 hg hpad
    (fun σ s h1 h2 h3 h4 h5 h6 h7 => hPc σ s h1 h2 h3 h4 h5 h6 h7 hrdi1) (fun s hat => ⟨s, [], [], hat, .refl _,
      hbl s hat, fun σ d2 hq => ?_⟩) hQg hcG hbG
  obtain ⟨σ', bs, hpost, hno, hNB, hdf2, hext⟩ := hQ σ s d2 hq
  exact ⟨σ', bs, _, hpost, fun a h => .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
    ⟨[], bs, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, fun _ => hext⟩

/-! ## `malloc` -/

/-- **`malloc(sz)` from a cut `A` of G to `B`**, its result the ghost `j` at `B`: `GMal`, the block null or a new
one besides `padF g`, the blocks the code is filling (named by ghosts the call keeps, `hpad`). The size is RDI's
value at the call, which a register may hold. -/
theorem g_mallocR (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs)
    (hAl : A.labels = labsG) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r : GRecs} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B A.rs.length Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi1 : (reg st1.data .rdi).toNat = sz) (h8 : 8 ≤ sz)
    (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + n)) →
      gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  have hA' : At2 k m0 2064 (Term.Out 2064 [] σ0 S m0) (Term.Hp σ0 m0) A P0 g st := by
    rw [← out_term]
    exact hA
  have hP : GP r.buf r.cl n g := hF.1.2.1
  refine Eventually.mono (Recs.held_malloc (N := 10) (p := A.rs.length) hmal (ctx_term hpre hS) (by omega)
    (by rw [hBr]) hBal hA' (regsOkG hpre hS hA hA0 hAl hAr hbn) hm hpc
    (hF.heldP (Q := fun _ => True) (.refl _) trivial)
    (fun s hat => blkIn_of hbn fun j' hj' b sz' hb i hi => by
      simpa only [List.append_assoc] using hbl s hat j' hj' b sz' hb i hi)
    hok (coveredP_mono (len10 hAr) hcv) hrsp hrdi1 h8 hrec2 (fun d2 q hq => by
      rw [hBb] at hq
      exact alignedG_ok (k := k) (d := d2) hpre hS hB0 (by rw [hBr]; exact hAr)
        ((hg d2 17 (by omega)).trans (base0 hA hA0).1) ((hg d2 46 (by omega)).trans (g46_label hA hAl hAr)) q hq)
    hj (padF := fun g' => padF g' ++ r.rb g') (fun d2 => by rw [hpad d2, GRecs.rb_eq (hg d2 22 (by omega))])
    (Q := fun g' => GP r.buf r.cl n g' ∧ Q g') (fun d2 => ⟨hP.keep fun j' hj' => hg d2 j' (by omega), hQ d2⟩))
    fun st2 ⟨g', hB⟩ => ⟨g', by
      have := hB.reP (P' := fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') (hMal_gMal hB.p)
      rw [← out_term] at this
      exact this⟩


/-- **`malloc(sz)` from a cut `A` of G to `B`**, `sz` a literal: `g_mallocR`. -/
theorem g_malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs)
    (hAl : A.labels = labsG) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r : GRecs} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B A.rs.length Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + n)) →
      gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') g' st2) st1 :=
  g_mallocR hmal hSr hpre hA0 hB0 hAr hBr hAl hBal hBb hbn hA hm hpc hF hbl hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 hrec2 hg hj hpad hQ

/-! ## A block `malloc` handed out, as a region -/

/-- **G's facts across a step that writes nothing.** -/
theorem GFacts.same {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : GFacts rt σ0 m0 n r pad g d) (hs : SameOutside d.dmem d'.dmem fun _ => False)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : GFacts rt σ0 m0 n r pad g d' := by
  obtain ⟨⟨hdf0, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  exact ⟨⟨hdf.trans hdf0, hP, σ, s, RtOk.write hrt hs hk fun a h => h.elim, hperm, fun x hx => (hnb x hx).kept hk,
    hat.move (fun p _ => hs p id) fun q _ i _ => hs _ id⟩, hpad⟩

/-- **The block `malloc` handed out, region `p` of `B`**: from a cut `A` of G whose `malloc` result (ghost `j`) is
nonzero, a step that writes nothing to `B`, `A`'s regions and the block: `GFacts` with the block among the blocks
the code is filling. -/
theorem g_blk (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) (hAl : A.labels = labsG) (hbn : BornG A = true)
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j sz : Nat}
    (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ A.rs, 0 < q.2 ∨ q = (22, 0)) (hsz : 0 < sz)
    (hBd : ∀ q ∈ A.dirty, q ∈ B.dirty) {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 A (fun g d => GMal rt σ0 m0 n r pad j sz g d ∧ Q g) g st) (hnz : g j ≠ 0)
    (hbl : ∀ s, GAt r st.data.dmem (fr0 m0) s → ∀ j' ∈ A.born, ∀ b sz', (A.regions g)[j']? = some (b, sz') →
      ∀ i < sz', InRegions (pad ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B A.rs.length Sy [] = true)
    (hw : writesWithin Sy [] = true) :
    AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r (pad ++ [(g j, sz)]) g' d ∧ Q g')
      (gOf [] (A.envAt k g st.data)) st' := by
  have hF := (hA.p.1.resolve_left fun h => hnz h.1).2.2
  have hH := hF.heldP perm_rb hA.p.2
  obtain ⟨⟨-, hP, σ, s, hrt, hperm, -, -⟩, -⟩ := hF
  beta_reduce at hperm
  have hpw := live_pairwise hrt hperm
  -- the result's buffer's base: its block's, apart from the new one, or `0` before it is there
  have h22 : Apart (g j) sz (g 22) 0 := by
    cases hbf : r.buf
    · have h0 : g 22 = 0 := by simpa [GP, hbf] using hP.1
      rw [h0]
      exact .inr (by simp)
    · have hp := List.pairwise_append.mp hpw
      have := hp.2.2 (g j, sz) (by simp) (g 22, 624) (by simp [hbf])
      unfold Apart at this ⊢
      dsimp only at this
      omega
  have hA' : At2 k m0 2064 (Term.Out 2064 [] σ0 S m0) (Term.Hp σ0 m0) A
      (fun g d => GMal rt σ0 m0 n r pad j sz g d ∧ Q g) g st := by
    rw [← out_term]
    exact hA
  have hreg : ∀ r', r' < A.rs.length → (B.regions g)[r']? = (A.regions g)[r']? := fun r' hr' => by
    rw [Cut.regions_get, Cut.regions_get, hBr, List.getElem?_append_left hr']
  have hdirty : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ []) a → InLim (B.envAt k g st'.data) B.dirty a := by
    rintro a ⟨q, hq, b, sz', hb, h1, h2⟩
    have hb' : (A.regions g)[q.1]? = some (b, sz') := hb
    exact ⟨q, hBd q (by simpa using hq), b, sz', (hreg q.1 (regions_lt (B := A.toCut) hb')).trans hb', h1, h2⟩
  have hB := Recs.held_blkG (N := 10) (P := fun g => GP r.buf r.cl n g ∧ Q g) (ctx_term hpre hS) hBr hBborn hBal
    (fun q hq => (hpos q hq).imp_right fun h => by subst h; exact h22) hsz hA'
    (regsOkG hpre hS hA hA0 hAl hAr hbn) (.inr ⟨hnz, hH⟩) hnz
    (fun s hat => blkIn_of hbn fun j' hj' b sz' hb i hi => by
      simpa only [List.append_assoc] using hbl s hat j' hj' b sz' hb i hi)
    hm hpc hok hw hdirty (by
      rw [hBb]
      exact alignedG_ok (k := k) (d := st'.data) (g := gOf [] (A.envAt k g st.data)) hpre hS hB0
        (by rw [hBr, List.take_append_of_le_length (len10 hAr)]; exact hAr) (base0 hA hA0).1 (g46_label hA hAl hAr))
  have := hB.reP (P' := fun g' d => GFacts rt σ0 m0 n r (pad ++ [(g j, sz)]) g' d ∧ Q g') (held_gFacts perm_rb hB.p)
  rw [← out_term] at this
  exact this

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
