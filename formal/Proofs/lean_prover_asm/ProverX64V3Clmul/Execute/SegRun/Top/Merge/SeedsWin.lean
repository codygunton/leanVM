module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep

/-!
# `merge`'s second half in `segments::run` (x86-64): read-only windows

The scans of the merge's second half read windows of memory (a table's group or bucket, the `Mem`'s
page slot or cell) from region 14 on, all read-only: no two of them need be apart. This module
proves an edge into such a template once, for any windows (`win_next`):

- `WinOk`: what a window needs: data memory, not wrapping, its bytes outer memory, apart from the
  five writable regions and from output `j`'s;
- `HeadB.winBlk`: a window of a block of the function or of the objects, the block not the outputs'
  (`StreamsOff` for the tables of output `j`);
- `KitRoOff` and `HeadB.winRo`: a table of one bucket reads 16 control bytes of hashbrown's static
  empty group, the kit's read-only data: in no block of the call and off the writable regions, from
  the entry's facts (`kitRoOff_of_pre`, at the entry, from `SegRunPre` and the entry's `RunEnv`);
- `win_next`: `At2` at the template from a leaf (`At2.next_out`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- **The kit's read-only data at the entry**: data memory, not the runtime's, none of what the call
writes (`WalkW`: the objects and the caller's blocks) or a dispatch. -/
def KitRoOff [Host] (c : Ctx) : Prop :=
  ∀ q, InRegions c.KS.ro q →
    ¬ c.σ0.own q ∧ (c.m0.dmem.get? q).isSome ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q ∧ ¬ c.E.writes c.σ0 c.m0 q

/-- **A read-only window** of `sz` bytes at `b`, output `j` at `o`: see the module's docstring. -/
structure WinOk [Kraken.Labels] (c : Ctx) (d : DataMem) (o b : BitVec 64) (sz : Nat) : Prop where
  map : Mapped d b sz
  noWrap : NoWrap b sz
  wrs : ∀ r ∈ Top.wrs c, Apart b sz r.1 r.2
  out : ∀ i < sz, Out c (b + BitVec.ofNat 64 i)
  obj : Apart b sz o 584

end

public section

/-! ## Windows -/

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem} {o : BitVec 64}

/-- Output `j`'s address is its slot, a window of the outputs' block, one of the function's. -/
theorem HeadB.out_slot (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) :
    ∃ (ob : BitVec 64) (L : Nat), o = slot ob j ∧ j < L ∧ (ob, outBytes * L) ∈ own ∧
      WordAt d (c.R + 24#64) 8 ob.toNat ∧ WordAt d (c.R + 16#64) 8 L := by
  obtain ⟨_, gs, _, _, ob, _, -, -, hgj, -, -, -, -, hob, -, h24, -, h16, -, h176'⟩ := hH.model
  exact ⟨ob, gs.length, BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2),
    (List.getElem?_eq_some_iff.mp hgj).1, hob, h24, h16⟩

/-- **A window** (`sz` bytes at its byte `x`) of a block of the objects, or of one of the function's
that is not the outputs'. -/
theorem HeadB.winBlk (hL : Layout c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {b : BitVec 64} {N : Nat}
    (hK : (b, N) ∈ bl ∨ (b, N) ∈ own ∧ ∀ (ob : BitVec 64) (L : Nat),
      WordAt d (c.R + 24#64) 8 ob.toNat → WordAt d (c.R + 16#64) 8 L → (b, N) ≠ (ob, outBytes * L))
    {x sz : Nat} (hsz : 0 < sz) (hx : x + sz ≤ N) : WinOk c d o (b + BitVec.ofNat 64 x) sz := by
  obtain ⟨ob, L, rfl, hj, hob, h24, h16⟩ := hH.out_slot h176
  have hso := hH.sofar
  have hlv : (b, N) ∈ xb ++ (bl ++ own) := List.mem_append_right _
    (hK.elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ h.1)
  have hlive := hso.live_of_lv hlv
  obtain ⟨hnwL, hpw⟩ := hH.objs.1
  have p3 := List.pairwise_append.mp (List.pairwise_append.mp hpw).1
  have p4 := List.pairwise_append.mp p3.1
  have hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 b N := fun w hw ↦ by
    rcases hK with h | h
    · exact p4.2.2 w (wrs_eq c ▸ hw) _ h
    · exact hH.wrs_own h.1 w hw
  have hw := win_of_live hL hso hlv hlive hwrs hsz hx
  have nwB : NoWrap b N := (hso.apart.2.2 _ hlive).2.1
  have nwO : NoWrap ob (outBytes * L) :=
    hnwL _ (List.mem_append_left _ (List.mem_append_right _ hob))
  have hap : Apart b N ob (outBytes * L) := by
    rcases hK with h | ⟨h, hne⟩
    · exact p3.2.2 _ (List.mem_append_right _ h) _ hob
    · exact pairwise_apart p3.2.1 h hob (hne ob L h24 h16)
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  have hO : Apart (slot ob j) 584 b N := apart_win nwO (by decide) hOw (apart_swap hap)
  exact ⟨hw.1, hw.2.1, fun r hr ↦ apart_win nwB hsz hx (apart_swap (hwrs r hr)), hw.2.2.2,
    apart_win nwB hsz hx (apart_swap hO)⟩

omit [Host] in
/-- The kit's read-only data is of the image `segments::run`'s precondition keeps. -/
theorem walkConsts_image [Kraken.Labels] : ∀ r ∈ SegRun.walkConsts,
    r ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun r hr ↦ by
  have ro : ∀ {x}, x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunRoRegions →
      x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun h ↦
    List.mem_append_right _ (List.mem_append_left _ h)
  have im : ∀ {x}, x ∈ WalkMem.roData ++ WalkMem.constRegs ++ errConstRegions →
      x ∈ ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions := fun h ↦
    List.mem_append_left _ (List.mem_append_left _ h)
  unfold SegRun.walkConsts at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact im (List.mem_append_left _ (List.mem_append_right _ hr))
      · exact List.mem_append_right _ (List.mem_append_right _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ro (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)))
      · exact im (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  · exact im (List.mem_append_right _ hr)

/-- **`KitRoOff` at the entry**, the callees' environment there (`RunEnv`). -/
theorem kitRoOff_of_pre
    (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (henv : RunEnv c c.σ0 c.tb0 c.m0.dmem) : KitRoOff c := fun q hq ↦ by
  obtain ⟨h1, h2, -⟩ := henv.kitSafe q (.inl hq)
  obtain ⟨r, hr, hin⟩ := hq
  exact ⟨h2, h1, fun hW ↦ walkConsts_off h hW r hr hin, (h.poolOff.1 q ⟨r, walkConsts_image r hr, hin⟩).1⟩

/-- **A static empty group's window**: 16 bytes of the kit's read-only data. -/
theorem HeadB.winRo (hKR : KitRoOff c) (hH : HeadB c s t yp p n j es' bl own xb σ tb d)
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) {e : BitVec 64}
    (hro : ∀ q, InRange e 16 q → InRegions c.KS.ro q) (hal : e.toNat % 16 = 0) :
    WinOk c d o e 16 := by
  obtain ⟨ob, L, rfl, hj, hob, -, -⟩ := hH.out_slot h176
  have nw : NoWrap e 16 := by
    unfold NoWrap
    have h := e.isLt
    have h2 : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := by norm_num
    rw [h2] at h ⊢
    generalize (2 : Nat) ^ 60 = M at h ⊢
    omega
  have hpos : ∀ r ∈ wrs c, 0 < r.2 := fun r hr ↦ by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  have hin : (ob, outBytes * L) ∈ xb ++ (bl ++ own) :=
    List.mem_append_right _ (List.mem_append_right _ hob)
  -- off the frame by the kit's safety now, off the objects by the entry's facts
  have offW : ∀ q, InRegions c.KS.ro q → ¬ InRegions (wrs c) q := fun q hq ⟨r, hr, hin⟩ ↦ by
    rw [wrs_eq] at hr
    rcases List.mem_cons.mp hr with e | hr
    · subst e
      exact (hH.env.1.kit_safe (.inl hq)).2 (hH.sofar.frame_stack hin)
    · exact (hKR q hq).2.2.1 ⟨r, List.mem_append_left _ hr, hin⟩
  refine ⟨fun i hi ↦ (hH.env.1.kit_safe (.inl (hro _ (inRange_off0 hi)))).1.2, nw, fun r hr ↦ ?_,
    fun i hi ↦ offW _ (hro _ (inRange_off0 hi)), ?_⟩
  · exact apart_of_inRange (by decide) (hpos r hr) fun q h1 h2 ↦ offW q (hro q h1) ⟨r, hr, h2⟩
  · refine apart_of_inRange (by decide) (by decide) fun q h1 h2 ↦ ?_
    obtain ⟨a1, a2, a3, a4⟩ := hKR q (hro q h1)
    exact hH.sofar.lv_not_entry hin a1
      (fun ⟨r, hr, h'⟩ ↦ a3 ⟨r, List.mem_append_right _ hr, h'⟩) a2 a4 (slot_sub hj h2)

end

/-! ## The edge -/

section
variable [Host] {c : Ctx}

/-- **A template's regions**: the base ones and its own. -/
theorem regions_of {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {C : Cut2}
    {rest : List (Nat × Nat)} (hrs : C.rs = Serial.baseRs ++ rest) :
    C.regions g = Top.baseRegions c ++ rest.map fun q ↦ (g q.1, q.2) := by
  show C.rs.map (fun q ↦ (g q.1, q.2)) = _
  rw [hrs]
  exact hg.regions 0 [] [] rest [] [] [] [] 0 [] [] []

/-- **A word of the `Mem` a template knows** (`memW`: region 3's word `o` is the ghost `v`). -/
theorem mem_word {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {C : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st) {rest : List (Nat × Nat)}
    (hrs : C.rs = Serial.baseRs ++ rest) {o v : Nat} (hw : (⟨3, o, 8, .var v⟩ : Write) ∈ C.words) :
    WordAt st.data.dmem (c.ma + BitVec.ofNat 64 o) 8 (g v).toNat := wordAt_full8 fun i hi ↦ by
  have hb : (C.envAt c.k g st.data).base 3 = c.ma :=
    Env.base_eq (n := 768) (show (C.regions g)[3]? = _ by rw [regions_of hg hrs]; rfl)
  have k : st.data.dmem.get? ((C.envAt c.k g st.data).base 3 + BitVec.ofNat 64 (o + i)) =
      some (Sym.byteOf (g v) i) := sc_known hA hw (j := i) hi
  rwa [hb, BitVec.ofNat_add, ← BitVec.add_assoc] at k

/-- **The windows are fresh** (`Fresh2` from region `14`) at a template `B` with output `j`'s region
(ghost `45`) and the windows `rest` after it, all read-only and new. -/
theorem fresh_ro {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {B : Cut2}
    {rest : List (Nat × Nat)} {ro : List Nat} (hrs : B.rs = Serial.baseRs ++ outR :: rest)
    (hro : B.ro = Serial.baseRo ++ ro) (hin : ∀ i < rest.length, 14 + i ∈ ro)
    (hborn : ∀ i < rest.length, 14 + i ∈ B.born) {m : MachineData}
    (hW : ∀ q ∈ rest, WinOk c m.dmem (g 45) (g q.1) q.2) : Fresh2 c.m0 m (Out c) B g 14 := by
  have hR := regions_of hg hrs
  have hget : ∀ r b k, 14 ≤ r → (B.regions g)[r]? = some (b, k) →
      ∃ q, rest[r - 14]? = some q ∧ g q.1 = b ∧ q.2 = k := fun r b k hr hb ↦ by
    rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length,
      List.map_cons, show r - 13 = (r - 14) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_map] at hb
    obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨q, hq, congrArg Prod.fst e, congrArg Prod.snd e⟩
  intro r hr b k hb
  obtain ⟨q, hq, rfl, rfl⟩ := hget r b k hr hb
  have hk : r - 14 < rest.length := (List.getElem?_eq_some_iff.mp hq).1
  have hre : 14 + (r - 14) = r := Nat.add_sub_cancel' hr
  have W := hW q (List.mem_of_getElem? hq)
  have hrro : r ∈ B.ro := by
    rw [hro]
    exact List.mem_append_right _ (hre ▸ hin _ hk)
  refine ⟨W.map, W.noWrap, fun r2 b2 k2 _ h2 hor ↦ ?_, fun h ↦ absurd (hre ▸ hborn _ hk) h,
    fun _ i hi ↦ .inl (W.out i hi)⟩
  -- the other region is writable: a writable base region or output `j`'s
  have hr2 : r2 ∉ Serial.baseRo ++ ro := hro ▸ hor.resolve_left fun h ↦ h hrro
  rcases (show r2 < 13 ∨ r2 = 13 ∨ 14 ≤ r2 by omega) with h13 | rfl | h14
  · rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at h2
    exact W.wrs _ (wrs_of_wIdx (wIdx_of r2 h13 fun h ↦ hr2 (List.mem_append_left _ h)) h2)
  · rw [hR, List.getElem?_append_right (Nat.le_of_eq (baseRegions_length c)), baseRegions_length,
      List.map_cons, Nat.sub_self, List.getElem?_cons_zero] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    exact W.obj
  · obtain ⟨q2, hq2, -, -⟩ := hget r2 b2 k2 h14 h2
    have h := hin _ (List.getElem?_eq_some_iff.mp hq2).1
    rw [Nat.add_sub_cancel' h14] at h
    exact absurd (List.mem_append_right _ h) hr2

/-- **A leaf into a template whose windows are fresh** (`Fresh2` from region 14; none for a template
with output `j`'s region only), its writes in `lim`; a byte `A` may have changed is one `B` lets change
or outer memory (`hcov`): `At2.next_out` with the windows' aliases `al` and the bounds `bd` past the
spills'. Output `j` (ghost `45`) at the frame's word `176` of the leaf's memory. -/
theorem win_next_of (hL : Layout c) {it : BitVec 64} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hrs : B.rs = Serial.baseRs ++ outR :: rest)
    (hal : B.aliases = outAl :: al) (hbd : B.bounds = Serial.spillAligned ++ bd)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a →
      InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty a ∨ Out c a)
    (h176 : WordAt st'.data.dmem (c.R + 176#64) 8 ((gOf σ (A.envAt c.k g st.data)) 45).toNat)
    (hfr : Fresh2 c.m0 st'.data (Out c) B (gOf σ (A.envAt c.k g st.data)) 14)
    (hals : ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hR := regions_of hg' hrs
  have hb0 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (B.regions _)[0]? = _ by rw [hR]; rfl)
  have hb13 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 13 =
      (gOf σ (A.envAt c.k g st.data)) 45 :=
    Env.base_eq (n := 584) (show (B.regions _)[13]? = _ by rw [hR]; rfl)
  refine hA.next_out hm hpc hok hfr (fun q hq ↦ ?_)
    (fun q hq ↦ ?_) (fun a h ↦ h.elim (fun h ↦ (hcov a h).imp id .inr) fun h ↦ False.elim h) hP
  · rw [hal] at hq
    rcases List.mem_cons.mp hq with e | hq
    · subst e
      show (B.envAt c.k _ st'.data).load 0 (176 + 8) 8 =
        (B.envAt c.k _ st'.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load hb0 h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
        BitVec.add_zero]
    · exact hals q hq
  · rw [hbd] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have h0 : ∀ r, r < 13 →
          (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? =
            (Top.baseRegions c)[r]? := fun r hr ↦ by
        show (B.regions (gOf σ (A.envAt c.k g st.data)))[r]? = _
        rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
      exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
        ((h0 11 (by decide)).trans rfl) q hq
    · exact hbds q hq

/-- **A leaf into a template with read-only windows** `rest` from region 14 (none for a template
with output `j`'s region only), its writes in `Serial.writable`: `At2.next_out` with the windows
(`WinOk`), the windows' aliases `al` and the bounds `bd` past the spills'. Output `j` (ghost `45`)
at the frame's word `176` of the leaf's memory. -/
theorem win_next (hL : Layout c) {it : BitVec 64} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hg : BaseG c it g) (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {rest : List (Nat × Nat)} {ro : List Nat}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hrs : B.rs = Serial.baseRs ++ outR :: rest) (hro : B.ro = Serial.baseRo ++ ro)
    (hal : B.aliases = outAl :: al) (hbd : B.bounds = Serial.spillAligned ++ bd)
    (hin : ∀ i < rest.length, 14 + i ∈ ro) (hborn : ∀ i < rest.length, 14 + i ∈ B.born)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    (hok : edgeOk2 σ A B 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true)
    (h176 : WordAt st'.data.dmem (c.R + 176#64) 8 ((gOf σ (A.envAt c.k g st.data)) 45).toNat)
    (hW : ∀ q ∈ rest, WinOk c st'.data.dmem ((gOf σ (A.envAt c.k g st.data)) 45)
      ((gOf σ (A.envAt c.k g st.data)) q.1) q.2)
    (hals : ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbds : ∀ q ∈ bd,
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' :=
  win_next_of hL hg hA hm hrs hal hbd hpc hσ hok
    (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
      (fun _ h ↦ h) a (.inl h)).elim .inl fun h ↦ False.elim h) h176
    (fresh_ro (hg.of_gOf hσ fun _ ↦ rfl) hrs hro hin hborn hW) hals hbds hP

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
