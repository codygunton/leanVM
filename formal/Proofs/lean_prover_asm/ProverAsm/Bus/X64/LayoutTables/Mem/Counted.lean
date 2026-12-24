module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Init
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# `Flushes::memory`: a call of `counted`

`counted(&side, counter)` from a cut of `memory` (`a_counted`): the closure `side` at the frame's 8 (`prefix`, the
frame's 32, `values`, `3`), `prefix` the record `constant(SEP_MEM)` at the frame's 32 and the address's copy at
56, `values` the entry's (RCX), the counter the record at `oc`; the call takes the counter's tree and leaves the
row, a `Vec<Form>` record at `o`. Its precondition (`countedPreM`): the entry's values and the address's tree as
at the entry (`blks_mine`, `vals_mine`), the frame's ranges, the callee's stack, the entry's regions and the
records' blocks pairwise apart (`disj_mix`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord usize_has live_pairwise)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- A list of regions pairwise apart, none wrapping, reordered. -/
theorem disjoint_perm {L L' : List (BitVec 64 × Nat)} (h : Statement.TranscriptTier.Disjoint L) (hp : L.Perm L') :
    Statement.TranscriptTier.Disjoint L' :=
  ⟨fun r hr => h.1 r (hp.mem_iff.mpr hr), (hp.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp h.2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F H : Nat} {σ0 σ : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 d1 : MachineData}

/-- **The frame's ranges, the callee's stack, regions of the entry and blocks the function allocated** are pairwise
apart, none wrapping: `callee_env` with the regions `E`, off the entry's stack, data memory then and none of them the
runtime's then. -/
theorem disj_mix (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {d0 : MachineData} (hrt : RtOk rt σ0 m0 σ d1) (hk : Kept m0.dmem d1.dmem)
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) {N : List (BitVec 64 × Nat)}
    (hN : ∀ x ∈ N, x ∈ σ.live ∧ NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) (hkb : Kept d0.dmem d1.dmem)
    (hNp : N.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) {E : List (BitVec 64 × Nat)}
    (hE : ∀ e ∈ E, OffStack m0 S e.1 e.2 ∧ Mapped m0.dmem e.1 e.2 ∧ (∀ i < e.2, ¬σ0.own (off e.1 i)) ∧ 0 < e.2)
    (hEp : E.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    Statement.TranscriptTier.Disjoint (frameAreas F m0 ws ++ stackRegion d1 Sr :: (E ++ N)) := by
  obtain ⟨-, -, -, hD⟩ := callee_env hC hSr hrsp hrt hk hws hwp hN hkb hNp
  have hD2 := List.pairwise_append.mp hD.2
  have hsN := List.pairwise_cons.mp hD2.2.1
  -- the entry's regions against the others
  have hEF : ∀ e ∈ E, ∀ a ∈ frameAreas F m0 ws, Apart a.1 a.2 e.1 e.2 := fun e he a ha => by
    unfold frameAreas at ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    exact Tables.apart_symm (apart_frame_off hC (hE e he).1 (hws w hw).2.2 (hws w hw).2.1)
  have hES : ∀ e ∈ E, Apart (stackRegion d1 Sr).1 (stackRegion d1 Sr).2 e.1 e.2 := fun e he =>
    Tables.apart_symm (offStack_callee hC hSr hrsp (hE e he).1).2
  have hEN : ∀ e ∈ E, ∀ x ∈ N, Apart e.1 e.2 x.1 x.2 := fun e he x hx =>
    newBlk_apart_entry (hN x hx).2.1 (hN x hx).2.2 (hE e he).2.2.2 (hE e he).2.1 (hE e he).2.2.1
  refine ⟨fun r hr => ?_, List.pairwise_append.mpr ⟨hD2.1, List.pairwise_cons.mpr ⟨fun y hy => ?_,
    List.pairwise_append.mpr ⟨hEp, hNp, hEN⟩⟩, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hD.1 r (List.mem_append_left _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hD.1 _ (List.mem_append_right _ (List.mem_cons_self ..))
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hE r hr).1.1
        · exact hD.1 r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · rcases List.mem_append.mp hy with hy | hy
    · exact hES y hy
    · exact hsN.1 y hy
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hD2.2.2 a ha _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hEF b hb a ha
      · exact hD2.2.2 a ha b (List.mem_cons_of_mem _ hb)

/-- **A block of the entry's trees is the function's to read.** -/
theorem blks_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {x : BitVec 64 × Nat}
    (hx : x ∈ formBlocks tA ++ tv.flatMap formBlocks) {i : Nat} (hi : i < x.2) :
    Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 i) := by
  have hl := h.2.2.2.2.2.2.1.2.2.1 x hx
  have hd := List.pairwise_append.mp (pre_disj h).2
  have hst : Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    Tables.apart_symm ((List.pairwise_cons.mp hd.2.1).1 x (List.mem_append_right _ hx))
  exact ⟨hl.2.1 i hi, (pre_rt h).2.2.1.1 x hl.1 i hi, not_scratchRet_of_apart hl.2.2 hst (pre_rt h).1.1
    (pre_rt h).1.2.1 hi, not_inRegions_nil⟩

/-- **A byte of the values is the function's to read.** -/
theorem vals_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) {i : Nat}
    (hi : i < 72) : Mine [] σ0 S m0 (reg m0 .rcx + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := rsA_ok h (r := (reg m0 .rcx, 72)) (by simp [rsA])
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **The entry's regions a `counted` reads**: the values, the address's tree and the values' trees, off the
entry's stack, data memory, none of them the runtime's, none empty, pairwise apart. -/
theorem entryRegs_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    (∀ e ∈ (reg m0 .rcx, 72) :: (formBlocks tA ++ tv.flatMap formBlocks), OffStack m0 S e.1 e.2 ∧
      Mapped m0.dmem e.1 e.2 ∧ (∀ i < e.2, ¬σ0.own (off e.1 i)) ∧ 0 < e.2) ∧
    ((reg m0 .rcx, 72) :: (formBlocks tA ++ tv.flatMap formBlocks)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  have hd := pre_disj h
  have hd2 := List.pairwise_append.mp hd.2
  have hpos : ∀ x ∈ formBlocks tA ++ tv.flatMap formBlocks, 0 < x.2 := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact Tables.formBlocks_pos hx
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      exact Tables.formBlocks_pos ht
  have hmem : ∀ x ∈ formBlocks tA ++ tv.flatMap formBlocks, x ∈ blks0 bP bL tA tv := fun x hx =>
    List.mem_append_right _ hx
  refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, ?_⟩⟩
  · rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨hmap, hoff, hown⟩ := rsA_ok h (r := (reg m0 .rcx, 72)) (by simp [rsA])
      exact ⟨hoff, hmap, hown, by simp⟩
    · have hl := h.2.2.2.2.2.2.1.2.2.1 e he
      have hst : Apart e.1 e.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
        Tables.apart_symm ((List.pairwise_cons.mp hd2.2.1).1 e (hmem e he))
      exact ⟨⟨hl.2.2, hst⟩, hl.2.1, fun i hi => (pre_rt h).2.2.1.1 e hl.1 i hi, hpos e he⟩
  · exact hd2.2.2 _ (by simp [rsA]) y (List.mem_cons_of_mem _ (hmem y hy))
  · exact (List.pairwise_append.mp (List.pairwise_cons.mp hd2.2.1).2).2.1

/-- **The values and their heights**, at a state whose bytes the function only reads are as at the entry. -/
theorem vals_kept (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0)
    (hkm : KeptMine σ0 S m0 d1) :
    FormSliceAt d1.dmem (reg m0 .rcx) vs.toList tv ∧ HeightsAt d1.dmem (reg m0 .rcx) vs.toList.length H := by
  obtain ⟨hl, hf⟩ := h.2.2.2.1
  have hH := h.2.2.2.2.2.1
  have h3 : vs.toList.length = 3 := Vector.length_toList
  have hsame : ∀ j, j + 24 ≤ 72 → Same m0.dmem d1.dmem (off (reg m0 .rcx) j) (off (reg m0 .rcx) j) 24 :=
    fun j hj i hi => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkm _ (vals_mine h hC (i := j + i) (by omega))
  refine ⟨⟨hl, fun i hi hi' => (hf i hi hi').move (hsame (24 * i) (by omega)) fun a ha => hkm _ ?_⟩,
    fun i hi => ?_⟩
  · obtain ⟨x, hx, j, hj, rfl⟩ := InRegions.cases ha
    exact blks_mine h (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)) hj
  · rw [h3] at hi
    obtain ⟨v, hv, hvH⟩ := hH i hi
    refine ⟨v, UsizeAt.move hv fun j hj => ?_, hvH⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hkm _ (vals_mine h hC (i := 24 * i + 8 + j) (by omega))

/-- **`counted`'s precondition** at a callee entered at the frame's base: the result at the frame's `o`, the closure
at 8 (`prefix` the frame's 32, the values, `3`), the counter at `oc`; `prefix`'s two forms and the counter as the
caller has them, the records' trees `N` (`prefix`'s first and the counter's) among the live blocks, new. -/
theorem countedPreM (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0)
    (hSr : Sr + 208 ≤ S) (hrsp : rspOf d1 = frB 208 m0) (hk0 : Kept m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {o oc : Nat} (ho : 80 ≤ o) (ho' : o + 24 ≤ 216)
    (hoc : 80 ≤ oc) (hoc' : oc + 24 ≤ 216) (hooc : o + 24 ≤ oc ∨ oc + 24 ≤ o)
    (hrdi : reg d1 .rdi = frB 208 m0 + BitVec.ofNat 64 o) (hrsi : reg d1 .rsi = frB 208 m0 + BitVec.ofNat 64 8)
    (hrdx : reg d1 .rdx = frB 208 m0 + BitVec.ofNat 64 oc)
    (henv : UsizeAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 8) (frB 208 m0 + BitVec.ofNat 64 32).toNat ∧
      UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 8) (reg m0 .rcx).toNat ∧
      UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 16) 3)
    {t0 tc : Option Node} {fc : FormRs}
    (hpre : FormSliceAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 32) [constant eGen, fA] [t0, tA])
    (hpH : HeightsAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 32) 2 H)
    (hfc : FormAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 oc) fc tc)
    (hfcH : HeightsAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 oc) 1 H)
    (hN : ∀ x ∈ formBlocks t0 ++ formBlocks tc, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hNp : (formBlocks t0 ++ formBlocks tc).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hlive0 : ∀ x ∈ σ0.live, x ∈ σ.live) :
    CountedClosurePre rt Sr H σ (frB 208 m0 + BitVec.ofNat 64 32) (reg m0 .rcx) [constant eGen, fA] vs.toList
      [t0, tA] tv fc tc d1 := by
  obtain ⟨hR, h16, hret⟩ := frame_callee h hC hSr hrsp hk0 hrt
  obtain ⟨hvals, hvH⟩ := vals_kept h hC hkm
  obtain ⟨hE, hEp⟩ := entryRegs_ok h
  have h3 : vs.toList.length = 3 := Vector.length_toList
  have hNpos : ∀ x ∈ formBlocks t0 ++ formBlocks tc, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hN x hx).1, (hN x hx).2, by
      rcases List.mem_append.mp hx with hx | hx <;> exact Tables.formBlocks_pos hx⟩
  let ws : List (Nat × Nat) := [(o, 24), (8, 24), (oc, 24), (32, 48)]
  have hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 208 + 8 ∧ 0 < w.2 := by
    intro w hw
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> omega
  have hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    simp [ws]
    omega
  obtain ⟨hmapG, hno, -, -⟩ := callee_env hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp
  have hD := disj_mix hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp hE hEp
  have hfa : frameAreas 208 m0 ws = [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24),
      (frB 208 m0 + BitVec.ofNat 64 32, 48)] := by
    rw [hrdi, hrsi, hrdx]; rfl
  rw [hfa] at hmapG hno hD
  unfold CountedClosurePre
  refine ⟨hR, hdf, h16, hret, (hmapG _ (List.mem_cons_self ..)).1, by rw [hrsi]; exact henv.1,
    by rw [hrsi]; exact henv.2.1, by rw [hrsi, h3]; exact henv.2.2, rfl, hpre, hvals,
    by rw [hrdx]; exact hfc, hpH, hvH, by rw [hrdx]; exact hfcH, fun x hx => ?_, ?_, fun a ha => ?_,
    (hmapG _ (List.mem_cons_self ..)).2⟩
  · -- the blocks: the records' trees, new, and the entry's, live since the entry
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    have hentry : ∀ x ∈ formBlocks tA ++ tv.flatMap formBlocks, x ∈ σ.live ∧ Mapped d1.dmem x.1 x.2 ∧
        NoWrap x.1 x.2 := fun x hx => by
      obtain ⟨hl, hmap, hnw⟩ := h.2.2.2.2.2.2.1.2.2.1 x hx
      exact ⟨hlive0 x hl, fun i hi => hk0 _ (hmap i hi), hnw⟩
    rcases hx with ((hx | hx) | hx) | hx
    · exact ⟨(hN x (List.mem_append_left _ hx)).1, (hN x (List.mem_append_left _ hx)).2.1,
        (hN x (List.mem_append_left _ hx)).2.2.1⟩
    · exact hentry x (List.mem_append_left _ hx)
    · exact hentry x (List.mem_append_right _ hx)
    · exact ⟨(hN x (List.mem_append_right _ hx)).1, (hN x (List.mem_append_right _ hx)).2.1,
        (hN x (List.mem_append_right _ hx)).2.2.1⟩
  · refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [h3, Nat.reduceMul, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.count_cons, List.count_append]
    omega
  · obtain ⟨r, hr, hin⟩ := ha
    simp only [h3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hno _ ⟨_, List.mem_cons_self .., hin⟩
    · exact hno _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · obtain ⟨-, ⟨hnw, -⟩, -⟩ := rsA_ok h (r := (reg m0 .rcx, 72)) (by simp [rsA])
      rw [inRange_iff hnw] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact mine_not_own hrt (vals_mine h hC hi)

/-- **The address's copy at the frame's 56**: from the frame's words, the entry's address's words, it holds the
address's form, its tree as at the entry, its height at most `H`. -/
theorem addr_moved (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {d1 : MachineData}
    (hkm : KeptMine σ0 S m0 d1)
    (hw : ∀ j < 3, UsizeAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 (56 + 8 * j))
      (word m0.dmem (off (reg m0 .rsi) (8 * j))).toNat) :
    FormAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 24) fA tA ∧
      ∃ v, UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 32) v ∧ v ≤ H := by
  obtain ⟨hmap, -, -⟩ := rsA_ok h (r := (reg m0 .rsi, 24)) (by simp [rsA])
  have hb := moved_bytes (d := d1.dmem) (b := frB 208 m0) (o := 56) hmap fun j hj t ht => by
    have := bytes_of_usizeAt (hw j hj) t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs : Same m0.dmem d1.dmem (reg m0 .rsi) (off (frB 208 m0 + BitVec.ofNat 64 32) 24) 24 := fun i hi => by
    rw [← hb i hi]
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hag : Agree m0.dmem d1.dmem (formBlocks tA) := fun a ha => by
    obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
    exact hkm _ (blks_mine h (List.mem_append_left _ hx) hi)
  refine ⟨h.2.2.1.move hs hag, ?_⟩
  obtain ⟨v, hv, hvH⟩ := h.2.2.2.2.1 0 (by omega)
  refine ⟨v, UsizeAt.move hv fun i hi => ?_, hvH⟩
  have := hs (8 + i) (by omega)
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
  rw [show 32 + 32 + i = 32 + 24 + (8 + i) by omega, show 24 * 0 + 8 + i = 8 + i by omega]
  exact this

/-- **What a `counted` reads from the frame** after a leaf from a `Std` cut that knows or wrote the closure's words
and the address's copy (`envW`, `addrW`): the closure's three words, and the address's form at the frame's 56. -/
theorem counted_args (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 c P g st) (hstd : RegsOk 208 6 σ0 S m0 c g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : (envW ++ addrW).all (hasWord c Sy) = true) (hg : AddrG m0 g)
    (hkm : KeptMine σ0 S m0 d1) :
    (UsizeAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 8) (frB 208 m0 + BitVec.ofNat 64 32).toNat ∧
      UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 8) (reg m0 .rcx).toNat ∧
      UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 16) 3) ∧
    FormAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 24) fA tA ∧
      ∃ v, UsizeAt d1.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 32) v ∧ v ≤ H := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hu : ∀ w ∈ envW ++ addrW, UsizeAt d1.dmem (frB 208 m0 + BitVec.ofNat 64 w.off)
      (w.v.eval (c.envAt k g st.data)).toNat := fun w hw' => by
    have hr : w.r = 0 := by
      simp only [envW, addrW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hoff : w.off + 8 ≤ 216 := by
      simp only [envW, addrW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact usize_has hA hm (List.all_eq_true.mp hw w hw') (by rw [hr]; exact hb0) hoff
  have hoff8 : ∀ j, off (frB 208 m0 + BitVec.ofNat 64 8) j = frB 208 m0 + BitVec.ofNat 64 (8 + j) := fun j => by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨?_, ?_, ?_⟩, addr_moved h hkm fun j hj => ?_⟩
  · have := hu ⟨0, 8, 8, .ptr 0 32⟩ (by simp [envW])
    rwa [show (Sym.ptr 0 32).eval (c.envAt k g st.data) = frB 208 m0 + BitVec.ofNat 64 32 from hstd.ptr 32] at this
  · have := hu ⟨0, 16, 8, .var 2⟩ (by simp [envW])
    rw [hoff8]
    rwa [show (Sym.var 2).eval (c.envAt k g st.data) = reg m0 .rcx from hA.fixed.regs .rcx] at this
  · have := hu ⟨0, 24, 8, .lit 3⟩ (by simp [envW])
    rw [hoff8]
    exact this
  · obtain ⟨h22, h23, h24⟩ := hg
    match j, hj with
    | 0, _ =>
      have := hu ⟨0, 56, 8, .var 22⟩ (by simp [addrW])
      rw [show (Sym.var 22).eval (c.envAt k g st.data) = g 22 from rfl, h22] at this
      exact this
    | 1, _ =>
      have := hu ⟨0, 64, 8, .var 23⟩ (by simp [addrW])
      rw [show (Sym.var 23).eval (c.envAt k g st.data) = g 23 from rfl, h23] at this
      exact this
    | 2, _ =>
      have := hu ⟨0, 72, 8, .var 24⟩ (by simp [addrW])
      rw [show (Sym.var 24).eval (c.envAt k g st.data) = g 24 from rfl, h24] at this
      exact this

/-- The records before a `counted`: `constant(SEP_MEM)` at the frame's 32, the counter `fc` at `oc`, the rows
`vs0`. -/
abbrev rB (oc : Nat) (fc : FormRs) (vs0 : List (Nat × List FormRs)) : GRecs :=
  { r0 with fs := [(32, constant eGen)] ++ [(oc, fc)], vs := vs0 }

/-- The records it keeps. -/
abbrev rK (vs0 : List (Nat × List FormRs)) : GRecs := { r0 with fs := [(32, constant eGen)], vs := vs0 }

/-- The records after it: the row `[constant(SEP_MEM), address, counter] ++ values` at `o`. -/
abbrev rA (o : Nat) (fc : FormRs) (vs0 : List (Nat × List FormRs)) (fA : FormRs) (vs : Vector FormRs 3) : GRecs :=
  { r0 with fs := [(32, constant eGen)], vs := vs0 ++ [(o, [constant eGen, fA] ++ fc :: vs.toList)] }

/-- **`counted(&side, counter)`**, from a cut `A` to `B` (no block being filled): the result at the frame's `o`,
the counter the record at `oc`, of height `0`; `prefix`'s second form, the address's copy at the frame's 56, as
the caller has it, and the closure's three words. The call takes the counter's tree and leaves the row a record. -/
theorem a_counted (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr H + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {A B : Cut2} (hAs : Std A = true)
    (hAd : DirtyOk 208 A = true) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → Prop} {o oc : Nat} {fc : FormRs} {vs0 : List (Nat × List FormRs)}
    (ho : 80 ≤ o) (ho' : o + 24 ≤ 216) (hoc : 80 ≤ oc) (hoc' : oc + 24 ≤ 216) (hooc : o + 24 ≤ oc ∨ oc + 24 ≤ o)
    (hoz : oc ∈ r0.hz) (hoz' : o ∉ r0.hz) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM k S σ0 m0 A (Held rt σ0 m0 208 P (rB oc fc vs0) []) g st)
    (hbl : BlkIn 6 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call countedClosureLabel B.i)) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [(0, o, o + 24)] [] = true) (hwo : WriteOk 6 [] A lim = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B 6) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.ptr 0 8)) (hrdx : Sy.reg .rdx = some (.ptr 0 oc))
    (hun : ((rB oc fc vs0).recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 208 (rB oc fc vs0))
    (hrecK : ∀ q ∈ (rK vs0).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrecK2 : RecsIn 208 (rK vs0))
    (henv : UsizeAt st1.data.dmem (frB 208 m0 + BitVec.ofNat 64 8) (frB 208 m0 + BitVec.ofNat 64 32).toNat ∧
      UsizeAt st1.data.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 8) (reg m0 .rcx).toNat ∧
      UsizeAt st1.data.dmem (off (frB 208 m0 + BitVec.ofNat 64 8) 16) 3)
    (haddr : FormAt st1.data.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 24) fA tA)
    (haddrH : ∃ v, UsizeAt st1.data.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) 32) v ∧ v ≤ H)
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC [] [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', AtM k S σ0 m0 B (Held rt σ0 m0 208 Q (rA o fc vs0 fA vs) []) g' st2) st1 := by
  have hC := ctx h (by omega)
  have hSr : Sr + 208 ≤ S := by unfold countedClosureStack specExtendStack at hSc; omega
  have hstd := (std_cut h hC hA hAs).regsOk
  have hw := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hkm := keptMine_leaf hC hA hAd hm hw hlo
  have hreg : ∀ (r : Reg64) (q : Nat), Sy.reg r = some (.ptr 0 q) →
      reg st1.data r = frB 208 m0 + BitVec.ofNat 64 q := fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hrdi1 := hreg .rdi o hrdi
  have hrsi1 := hreg .rsi 8 hrsi
  have hrdx1 := hreg .rdx oc hrdx
  -- the records' shape: the counter last
  have hsplit : ∀ s, GAt (rB oc fc vs0) st1.data.dmem (frB 208 m0) s →
      GAt (rK vs0) st1.data.dmem (frB 208 m0) { s with forms := s.forms.take 1 } ∧
        FormAt st1.data.dmem (off (frB 208 m0) oc) fc ((s.forms.drop 1).headD none) ∧
        s.blocks (rB oc fc vs0) = GShape.blocks (rK vs0) { s with forms := s.forms.take 1 } ++
          formBlocks ((s.forms.drop 1).headD none) := fun s hat => by
    obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := rK vs0) (ops := [(oc, fc)]) hat
    have h1 : (rK vs0).fs.length = 1 := rfl
    rw [h1] at hat0 hl hts hbs
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
    have := hts 0 (by simp) (by rw [ht]; simp)
    have e : (s.forms.drop 1).headD none = t := by rw [ht]; rfl
    simp only [ht, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this hbs
    rw [e]
    exact ⟨hat0, this, hbs⟩
  refine held_call (rk := rK vs0) (r' := rA o fc vs0 fA vs) (ws := [(o, 24)]) (padF := fun _ => [])
    (σs := []) (res := []) (resM := [])
    (Pc := fun σ s => CountedClosurePre rt (countedClosureStack Sr H) H σ (frB 208 m0 + BitVec.ofNat 64 32)
      (reg m0 .rcx) [constant eGen, fA] vs.toList [s.forms.headD none, tA] tv fc ((s.forms.drop 1).headD none))
    (Qc := fun σ s => CountedClosurePost rt (countedClosureStack Sr H) σ [constant eGen, fA] vs.toList fc
      ((s.forms.drop 1).headD none))
    (fun σ s => hcnt _ H σ _ _ _ _ _ _ _ _ le_rfl) hC hSc hBl hBal hA hstd hm hpc hF
    (fun w hw => by rw [List.mem_singleton.mp hw]; simpa using ho') hok hcv hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrecK q hq) hrecK2
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ?_) hQg
  · -- `counted`'s precondition
    have hfl : s.forms.length = 2 := hat.2.2.2.1
    obtain ⟨t0, tc, hsf⟩ : ∃ t0 tc, s.forms = [t0, tc] := by
      match hm' : s.forms, hfl with
      | [t0, tc], _ => exact ⟨t0, tc, rfl⟩
    have h0 := hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)
    have h1 := hat.2.2.2.2 1 (by simp) (by rw [hsf]; simp)
    simp only [hsf, List.singleton_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    simp only [hsf, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    have hblk : formBlocks t0 ++ formBlocks tc = s.forms.flatMap formBlocks := by simp [hsf]
    have hsub : (formBlocks t0 ++ formBlocks tc).Sublist ([] ++ s.blocks (rB oc fc vs0)) := by
      rw [hblk, List.nil_append]
      simp only [GShape.blocks]
      exact List.sublist_append_right _ _
    have hN : ∀ x ∈ formBlocks t0 ++ formBlocks tc, x ∈ σ.live ∧ NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx =>
      ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub.subset hx)), hnb x (hsub.subset hx)⟩
    have hNp := (live_pairwise hrt hperm).sublist hsub
    have hc0 : FormAt st1.data.dmem (off (frB 208 m0 + BitVec.ofNat 64 32) (24 * 0)) (constant eGen) t0 := by
      rw [show off (frB 208 m0 + BitVec.ofNat 64 32) (24 * 0) = off (frB 208 m0) 32 by simp [off]]
      exact h0.1
    obtain ⟨v0, hv0, hv0H⟩ := h0.2 (by simp [r0]) 0 (by omega)
    obtain ⟨vc, hvc, hvcH⟩ := h1.2 hoz 0 (by omega)
    refine countedPreM h hC hSc hrsp1 hk0 hrt hkm hdf ho ho' hoc hoc' hooc hrdi1 hrsi1 hrdx1 henv
      ⟨rfl, fun i hi hi' => ?_⟩ (fun i hi => ?_) h1.1 (fun i hi => ⟨vc, ?_, by omega⟩) hN hNp
      (fun x hx => hperm.mem_iff.mpr (List.mem_append_right _ hx))
    · match i, hi with
      | 0, _ => exact hc0
      | 1, _ => exact haddr
    · match i, hi with
      | 0, _ => exact ⟨v0, hv0, by omega⟩
      | 1, _ => exact haddrH
    · obtain rfl : i = 0 := by omega
      exact hvc
  · -- the records the call keeps, and what it leaves
    obtain ⟨hat0, -, hbs⟩ := hsplit s hat
    refine ⟨{ s with forms := s.forms.take 1 }, formBlocks ((s.forms.drop 1).headD none), [], hat0, ?_, ?_,
      fun σ d2 hq => ?_⟩
    · rw [hbs]
      simpa using List.perm_append_comm
    · exact Arith.blkIn_mono hbl fun x hx => nomatch hx
    obtain ⟨σ', sh, hpost, hrow, hsw, hH, -, hno, hdf2⟩ := hq
    refine ⟨σ', sh.blocks, _, hpost, fun a ha => ?_, fun a ha hg => ?_,
      ⟨_, _, [], hsw, by simp, by simp⟩, fun b hb i hi => ?_, hdf2, fun _ hk => ?_⟩
    · rcases ha with ha | ha
      · exact .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact ha⟩
      · exact .inr ha
    · rcases ha with ha | ha
      · exact hno a ⟨_, List.mem_singleton_self _, ha⟩
      · exact absurd ha hg
    · exact ((hH b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim)
    · rw [hrdi1] at hrow
      obtain ⟨h1, h2⟩ := hk.pushVec (o := o) hrow (fun h => absurd h hoz')
      exact ⟨_, h1, by simpa [rA] using h2⟩
end

end

end ProverAsm.Bus.X64.LayoutTables.Mem
