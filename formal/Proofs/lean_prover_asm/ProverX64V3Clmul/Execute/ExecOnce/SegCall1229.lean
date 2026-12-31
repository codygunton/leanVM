module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanTop
public import ProverX64V3Clmul.Execute.ExecOnce.To1216
public import ProverX64V3Clmul.Execute.ExecOnce.Call1249
public import ProverX64V3Clmul.Execute.ExecOnce.CallBack
public import ProverX64V3Clmul.Execute.ExecOnce.EntryTight
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
import ProverX64V3Clmul.Execute.ExecOnce.WalkFromSeg
import ProverX64V3Clmul.Execute.ExecOnce.Glue2
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverX64V3Clmul.Execute.ExecOnce.PlanFold
import ProverX64V3Clmul.Execute.ExecOnce.TightCall
import ProverAsm.Heavy

/-!
# `execute_once` from 1216 to `segments::run`'s entry, with its precondition (x86-64)

`to_segRun`: from 1216 with the flag set, the code reaches `segments::run`, and there `SegRunPre` holds at the real
runtime, for each opening of the walk's runtime (`RtOpen`) and each pool's environment (`PoolIn`).
`EntrySeg` is what the entry gives, `DispSeg` what `Plan::new`'s dispatch leaves.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM.Parameters (E)

@[expose] public section

/-- **What the walk knows at the call** besides the callee's precondition: its runtime `σ'` in `d`, the data memory kept, each area of the entry with
the entry's bytes, and the shared reads (`wb pb`: the witness's blocks, the plan's buffers) none of its memory; the links'
table of its `Mem` has the static empty group. -/
structure CallKeep [Kraken.Labels] (c : Call) (wb pb : List Region) (σ' : RtState) (d : MachineData) : Prop where
  now : ∃ B, c.fr.RtNow σ' B d
  keeps : c.fr.Keeps d
  same : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ q, InRange a n q → d.dmem.get? q = c.m0.dmem.get? q
  reads : ∀ q, eoReadsOf c wb pb q → ¬ σ'.own q ∧ GotApart q 1
  links : LinksStatic d.dmem (reg d .rdx)

/-- **What the call takes from the entry**: where the live blocks, the read-only data and the shared reads lie, the
image's bytes, the program, the witness's columns in the blocks `wb`, the caller's empty `Vec<Lanes>` (`hk`). -/
structure EntrySeg [Host] (c : Call) (cp : Compiled) (wit : List (String × List (List E))) (wb : List Region)
    (hk : VecHdr) (lq : Nat → BitVec 64) (ops : BitVec 64) : Prop where
  entry : Entry c
  live : EntryLive c
  ro : EntryRo c
  image : SegRunImage c.m0.dmem
  loop : LoopRo c
  reads : EntryReadsOf c wb (hk.block lanesBytes)
  lanes : ∀ b ∈ hk.block lanesBytes, b ∈ c.σ.live
  vec : VecHdrAt c.m0.dmem c.vec hk 0
  vecForm : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0
  witOf : WitOf c wit (witWe c)
  witSrc : WitSrc wb c.m0.dmem wit (witWe c)
  hints : HintsAt c c.m0.dmem cp lq
  prog : ProgSrc c c.m0.dmem cp ops

/-- **What `Plan::new`'s dispatch leaves**, its ghosts `g0`: the index table, in a block of the others `E'`, and the
ghosts of the main frame, the instructions, the lists' buffer, number and capacity. -/
structure DispSeg (cp : Compiled) (mf : Nat) (lp : BitVec 64) (E' : List Region) (G : DataMem → Prop)
    (g0 : Nat → BitVec 64) : Prop where
  tab : ∀ d, G d → AtOk d (g0 32) cp.prog.size (hmFold cp.prog.size cp.hints cp.hints.length).1
  blk : (g0 32, 4 * cp.prog.size) ∈ E'
  g30 : g0 30 = BitVec.ofNat 64 mf
  g31 : g0 31 = BitVec.ofNat 64 cp.prog.size
  g34 : g0 34 = lp
  g45 : g0 45 = BitVec.ofNat 64 cp.hints.length
  g35 : g0 35 = BitVec.ofNat 64 cp.hints.length

end

public section

/-! ## No hint prints -/

private theorem numberTask_print : ∀ (l : List RHint) (st : List (String × Nat) × List Nat × Bool), st.2.2 = false →
    (∀ x ∈ l, x.isPrint = false) → (l.foldl numberStep st).2.2 = false
  | [], _, h, _ => h
  | a :: l, st, h, hl => by
    refine numberTask_print l _ ?_ fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨names, ids, p⟩ := st
    have hp : p = false := h
    subst hp
    unfold numberStep
    dsimp only
    split
    · rfl
    · exact hl a List.mem_cons_self

private theorem renumber_print (wit : List (String × List (List E))) : ∀ (l : List PartT) (st : RenState),
    st.2.2.2.2 = false → (∀ x ∈ l, x.2.2 = false) → (l.foldl (renumberStep wit) st).2.2.2.2 = false
  | [], _, h, _ => h
  | a :: l, st, h, hl => by
    refine renumber_print wit l _ ?_ fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    have ha := hl a List.mem_cons_self
    obtain ⟨s1, s2, s3, s4, p⟩ := st
    obtain ⟨a1, a2, a3⟩ := a
    have hp : p = false := h
    have ha : a3 = false := ha
    subst hp ha
    rfl

/-- **The flag `printing` is off** at the end of the parts, if no hint prints. -/
theorem planFold_print {cp : Compiled} {wit : List (String × List (List E))}
    (h : ∀ e ∈ cp.hints, ∀ x ∈ e.2, x.isPrint = false) : (planFold cp wit).2.2.2.2 = false := by
  unfold planFold
  refine renumber_print wit _ _ rfl fun p hp ↦ ?_
  obtain ⟨run, hr, rfl⟩ := List.mem_map.mp hp
  refine numberTask_print _ _ rfl fun x hx ↦ ?_
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  unfold chunks at hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
  have hl := List.mem_of_mem_drop (List.mem_of_mem_take hl)
  rw [← hmFold_full] at hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hi' : i < cp.hints.length := by rwa [hmFold_len (Nat.le_refl _)] at hi
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp (hmFold_get (nc := cp.prog.size) (Nat.le_refl _) hi')
  rw [e] at hx
  exact h _ (List.getElem_mem hi') x hx

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g0 g1 : Nat → BitVec 64} {cp : Compiled}
  {wit : List (String × List (List E))} {Es : List Region} {F : DataMem → Prop} {ph : Nat → PartHdr}
  {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} {lp : BitVec 64} {lq : Nat → BitVec 64} {E' wb : List Region}
  {G : DataMem → Prop} {mf : Nat} {v0 v1 : E} {st : MachineState} {hk : VecHdr} {ops : BitVec 64}
  {pr : LeanIsaProgram}

/-- **`segments::run`'s precondition at a call from 1216**, for each state `d` that keeps what the call takes (`SegIn`):
the real runtime, `TABLE` and the pool's environment are given there; few of the shared reads are enough, for an entry with few bytes (`EntryTight`). The stop's 24 bytes, from `88`, are none of what
the run writes or of the call's stack. -/
theorem segRunPre_at [WalkMem.SitesLaw] (hS : EntrySeg c cp wit wb hk lq ops) (hDs : DispSeg cp mf lp E' G g0)
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i))
    (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (hK : 4 * (hmFold cp.prog.size cp.hints cp.hints.length).2.2 < 2 ^ 64)
    (hmf : mf < 2 ^ 32) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size < 2 ^ 32)
    (hu : max (cp.prog.size + 2) mf < ProverAsm.Model.Hints.maxIndex) {seg : Bool}
    (h : At1216 k c D g0 (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) E' G mf cp.prog.size v0 v1 seg st) {d : MachineData}
    (hd : SegIn c st.data d) :
    ∃ (σ' : RtState) (bl : List Region), RtPre c.rt c.S σ' d ∧
      CallKeep c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E') σ' d ∧ (∀ a, WalkW d bl a → ¬ σ'.own a) ∧ StopFree c d bl ∧
      (∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E',
        b ∈ σ'.live ∧ b ∉ bl) ∧
      (EntryTight c cp wit → TightAt (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E')) (planNew cp wit).1 pr
        (planNew cp wit).1.streams d) ∧
      (∃ B0 Fo, c.fr.RtNow σ' B0 d ∧ CallBlks c B0 Fo (hk.block lanesBytes) ∧ bl = Fo ++ hk.block lanesBytes ∧
        B0.Perm (Fo ++ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length E') ∧ B0.Nodup) ∧
      ∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
        S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb d →
        PoolIn Ev r (S + segRunFrame) threads bl d →
        SegRunPre (fixedKit (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp
          cp.hints.length E')) rowsHeld) Ev rt S r (planNew cp wit).1 pr threads
          (callState (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) mf cp.prog.size v0 v1) [] bl tb d := by
  obtain ⟨H, ss, ps, tm, hsv, g, hh, pt, pg, a1, a2, a3, a4, a5, hM, a7, a8, hA⟩ := h
  have he := hS.entry
  have hPM : PMem c g0 _ _ _ hh pt pg _ _ _ g st.data := hA.p
  have gh : ∀ j < 53, g j = g0 j := hPM.ghosts
  obtain ⟨σ', hrt0⟩ := hPM.rt
  have hrt := (hd.rt _ _ hrt0).1
  -- An area of the entry has the entry's bytes; a block that the walk reads is an area.
  have same : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ q, InRange a n q →
      d.dmem.get? q = c.m0.dmem.get? q := fun ha q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hq
    exact area_same_call he hD hA hrt0 hd ha hi
  have blk : ∀ b ∈ callerBlksOf c wb, c.fr.Area b.1 b.2 := fun b hb ↦ by
    have hl := (hS.reads.live b hb).1
    have hm := he.ok.2.2.1.2.2 b hl
    exact ⟨hm.1, hm.2.1, Apart.symm' (hS.live.stack b hl), he.ok.2.2.1.1 b hl⟩
  have hs0 : ∀ q, ProgIn c q → d.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact same he.prog q hq
    · exact same (blk b (List.mem_append_left _ hb)) q hq
  have hsw : ∀ q, InRegions wb q → d.dmem.get? q = c.m0.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦
    same (blk b (List.mem_append_right _ hb)) q hq
  have hv : VecHdrAt d.dmem c.vec hk 0 := Hints.VecHdrAt.of_agree hS.vec fun q hq ↦ same he.vec q hq
  have hC := callMem_1216 hM hA hd
  have hmem : mem1026 c (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) H ss ps hsv lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) G d.dmem := hC.cnt.1.1
  have hG : G d.dmem := hmem.1.1.1.2
  have hlen : hsv.length = (hmFold cp.prog.size cp.hints cp.hints.length).2.2 := a3
  refine ⟨σ', callBlk H hk mf cp.prog.size (g 168) hh pt pg, he.ok.rtPre_call hrt hd.rsp hd.keeps,
    ⟨⟨_, hrt⟩, hd.keeps, fun ha q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hq
      exact area_same_call he hD hA hrt0 hd ha hi, fun q hq ↦ by
      obtain ⟨-, r2, -, -, r5, -⟩ := reads_call he hS.live hS.ro hS.reads hrt hd (callBlks_1229 blk_perm hPM.nd hS.lanes)
        (fun b hb ↦ ⟨blk_perm.mem_iff.1 (List.mem_append_right _ hb), (planBufs_1229 he hPM.nd hS.lanes hrt b hb).2⟩) rfl q hq
      exact ⟨r2, fun l hl i hi hx ↦ by
        obtain rfl := BarFix.one hx
        exact r5 l hl i hi rfl⟩, linksStatic_call hd (callMem_1216 hM hA hd)⟩,
    wOwn_1229 he hS.live hPM.nd hS.lanes hd hrt, stop_1229 he hS.live hPM.nd hS.lanes hd hrt,
    planBufs_1229 he hPM.nd hS.lanes hrt, ?_,
    ⟨_, _, hrt, callBlks_1229 blk_perm hPM.nd hS.lanes, rfl, blk_perm.symm, hPM.nd⟩, ?_⟩
  · intro hT
    obtain ⟨hdr, p1, p2, p3⟩ := planSrc_1229 (wb := wb) (E' := E') he hA hd hrt hC hS.witOf a2 hlen
      ((gh 31 (by decide)).trans hDs.g31) ((gh 34 (by decide)).trans hDs.g34) ((gh 45 (by decide)).trans hDs.g45)
      a5.g66 a5.g70 (by omega) (fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
      (by rw [gh 32 (by decide)]; exact hDs.tab _ hG) (by rw [gh 32 (by decide)]; exact hDs.blk) hS.hints hS.prog hs0 h32
    have hmo : modelAt (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).T = planFold cp wit := modelAt_plan rfl rfl
    have e8 : runA c + BitVec.ofNat 64 8 = c.fr.base + BitVec.ofNat 64 816 := addr_add _ _ _
    have e728 : memA c + BitVec.ofNat 64 728 = c.fr.base + BitVec.ofNat 64 2224 := addr_add _ _ _
    refine tightAt_call (x := planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (wb := wb) hT p1 p3 (p2 ▸ planLists_new) ?_ h0 (by omega)
      (fun q hq ↦ hs0 q (hS.prog.sitesR q hq)) ?_ a2 hS.witOf hmo hmem.1.2 ?_ hS.witSrc hsw (fun _ hq ↦ eoReadsOf_program hq)
      fun q ⟨b, hb, hq⟩ ↦ .inr (.inl ⟨b, List.mem_append_right _ hb, hq⟩)
    · obtain ⟨_, _, e⟩ := a2.mod
      have e1 : planIds cp wit = hsv := by
        show (planFold cp wit).2.2.2.1 = hsv
        rw [← hmo, ← e]
      rw [e1, hlen, hmFold_k (Nat.le_refl _), List.take_length, List.length_flatMap]
      exact hT.hints
    · rw [hd.rdx, p3]
      exact e728.symm ▸ hC.s.w.prog
    · have h1 := hC.run.sPtr
      rw [a4.g57] at h1
      rw [hd.rcx]
      exact e8.symm ▸ h1
  intro rt S threads r tb Ev hSS hR hV
  have hPI := planIn_1229 (wb := wb) (K := rowsHeld) (E' := E') he hA hd hrt hC hS.witOf a2 hlen
    ((gh 31 (by decide)).trans hDs.g31) ((gh 34 (by decide)).trans hDs.g34) ((gh 45 (by decide)).trans hDs.g45)
    a5.g66 a5.g70 (by omega) (fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
    (by rw [gh 32 (by decide)]; exact hDs.tab _ hG) (by rw [gh 32 (by decide)]; exact hDs.blk) hS.hints hS.prog hs0 hwf
    hins h0 h32 (by omega)
  exact segRunPre_1229 hSS he hS.live hS.ro hS.image hS.loop hD hS.reads hS.lanes hv hS.vecForm a8 a1 a2 a4 hS.witOf hM
    hA hDs.g30 hDs.g31 hmf (by omega) hu hd hrt hR
    (entries_call hS.witOf a2 hmem.1.2 hS.witSrc hsw) hPI hV

/-- No print hint: the plan's flag, as 1216 has it. -/
private theorem print_1216 (hnp : ∀ e ∈ cp.hints, ∀ x ∈ e.2, x.isPrint = false) {n : Nat} {g : Nat → BitVec 64}
    (a5 : HsG (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp)
      (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).T n g) : g 67 = 0#64 := by
  have hm : modelAt (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp)
      (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).T = planFold cp wit := modelAt_plan rfl rfl
  rw [a5.g67]
  unfold prV
  rw [hm, planFold_print hnp]
  rfl

/-- The ghosts of the plan's buffers past the parts' loop, for the drops: the index table's, the lists' and the stream numbers'. -/
private structure PlanGhosts (nc L K : Nat) (g0 g : Nat → BitVec 64) (lp hp : BitVec 64) : Prop where
  g31 : g 31 = BitVec.ofNat 64 nc
  g32 : g 32 = g0 32
  g34 : g 34 = lp
  g35 : g 35 = BitVec.ofNat 64 L
  g69 : g 69 = BitVec.ofNat 64 K
  g70 : g 70 = hp

omit [Host] in
private theorem PlanGhosts.of {nc L K : Nat} {g0 g g' : Nat → BitVec 64} {lp hp : BitVec 64} (h : PlanGhosts nc L K g0 g lp hp) (hg : ∀ j, g' j = g j) :
    PlanGhosts nc L K g0 g' lp hp := by
  obtain rfl : g' = g := funext hg
  exact h

omit [Host] in
private theorem planGhosts [Kraken.Labels] {bl : List Region} {M : DataMem → Prop} {u n used n' : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64}
    {cells : Nat → ProverAsm.Model.Execute.Cell} {g : Nat → BitVec 64} {d : MachineData} (hDs : DispSeg cp mf lp E' G g0)
    (a5 : HsG (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).T n' g)
    (hP : PMem c g0 bl M u h pt pg n used cells g d) :
    PlanGhosts cp.prog.size cp.hints.length (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp).K g0 g lp hp :=
  ⟨(hP.ghosts 31 (by decide)).trans hDs.g31, hP.ghosts 32 (by decide), (hP.ghosts 34 (by decide)).trans hDs.g34,
    (hP.ghosts 35 (by decide)).trans hDs.g35, a5.g69, a5.g70⟩

omit [Host] in
private theorem planBlk_of' {nc L K : Nat} {g0 g : Nat → BitVec 64} {lp hp : BitVec 64} (h : PlanGhosts nc L K g0 g lp hp) (h0 : 0 < nc) (h1 : nc < 2 ^ 64)
    (h2 : L < 2 ^ 64) (h3 : K < 2 ^ 64) :
    (hsBlk K hp ++ (lsBlk L lp ++ [(g0 32, 4 * nc)])).Perm (planBlk g (4 * nc) (32 * L) (4 * K) []) :=
  h.g32 ▸ planBlk_of h.g31 h0 h1 h.g34 h.g35 h2 h.g69 h3 h.g70

/-- **From 1216 to `segments::run`**, its precondition there. -/
theorem to_segRun [WalkMem.SitesLaw] (hpl : Placed code k) (hS : EntrySeg c cp wit wb hk lq ops)
    (hDs : DispSeg cp mf lp [(g0 32, 4 * cp.prog.size)] G g0)
    (hnp : ∀ e ∈ cp.hints, ∀ x ∈ e.2, x.isPrint = false) (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (hK : 4 * (hmFold cp.prog.size cp.hints cp.hints.length).2.2 < 2 ^ 64)
    (hmf : mf < 2 ^ 32) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size < 2 ^ 32)
    (hu : max (cp.prog.size + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hL : cp.hints.length < 2 ^ 64)
    (h : At1216 k c (fun _ ↦ False) g0 (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) [(g0 32, 4 * cp.prog.size)] G mf cp.prog.size v0 v1 true st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Kraken.label! segRunLabel ∧ retOf st'.data = Host.addrOf (k + 1230)) ∧ SegIn c st.data st'.data ∧
      ∃ (σ' : RtState) (bl : List Region), RtPre c.rt c.S σ' st'.data ∧
        CallKeep c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])
          σ' st'.data ∧
        (∀ a, WalkW st'.data bl a → ¬ σ'.own a) ∧
        (∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)],
          b ∈ σ'.live ∧ b ∉ bl) ∧
        CallBack k c hk true σ' bl st'.data ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])) (planNew cp wit).1 pr
        (planNew cp wit).1.streams st'.data) ∧
        ∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
          S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb st'.data →
          PoolIn Ev r (S + segRunFrame) threads bl st'.data →
          SegRunPre (fixedKit (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp
            cp.hints.length [(g0 32, 4 * cp.prog.size)])) rowsHeld) Ev rt S r (planNew cp wit).1 pr threads
            (callState (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) mf cp.prog.size v0 v1) [] bl tb
            st'.data) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hh, pt, pg, -, -, -, -, a5, -, a7, -, hA⟩ := id h
  have hG := planGhosts hDs a5 hA.p
  refine (to_call_leaf hpl hS.entry (BitVec.eq_of_toNat_eq a7) (print_1216 hnp a5) hA).mono fun st' ⟨h1, hd, hm, h2⟩ ↦ ?_
  have hpc := And.intro h1 h2
  obtain ⟨σ', bl, h1, hk', h2, -, h5, h6, ⟨B0, Fo, b1, b2, b3, b4, b5⟩, h3⟩ := segRunPre_at hS hDs (fun _ _ _ _ _ ↦ id) hwf hins hK hmf h0 h32 hu h hd
  exact ⟨hpc, hd, σ', bl, h1, hk', h2, h5, ⟨g, _, st, B0, Fo, _, _, _, _, hA, hm, hd, b1, b2, b3, b4, b5,
    planBlk_of' hG h0 (by omega) hL (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hK)⟩, h6, h3⟩

/-- **From 1216 to `walk::<Mem>`** (1249), the flag `segments` clear, its precondition there with the stop `never`; few of the shared reads are enough, for an entry with few bytes (`EntryTight`). -/
theorem to_walkMem [WalkMem.SitesLaw] (hpl : Placed code k) (hS : EntrySeg c cp wit wb hk lq ops)
    (hDs : DispSeg cp mf lp [(g0 32, 4 * cp.prog.size)] G g0)
    (hwf : PlanWF (planNew cp wit).1)
    (hins : InsMatch (planNew cp wit).1 pr) (hK : 4 * (hmFold cp.prog.size cp.hints cp.hints.length).2.2 < 2 ^ 64)
    (hmf : mf < 2 ^ 32) (h0 : 0 < cp.prog.size) (h32 : cp.prog.size < 2 ^ 32)
    (hu : max (cp.prog.size + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hL : cp.hints.length < 2 ^ 64)
    (h : At1216 k c (fun _ ↦ False) g0 (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length lq
      (listLen cp.hints) (listFirst cp.prog.size cp.hints) [(g0 32, 4 * cp.prog.size)] G mf cp.prog.size v0 v1 false st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st'.data = Host.addrOf (k + 1250)) ∧
      SegIn c st.data st'.data ∧ reg st'.data .r9 = c.fr.base + 88#64 ∧
      ∃ (σ' : RtState) (bl : List Region), RtPre c.rt c.S σ' st'.data ∧
        CallKeep c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])
          σ' st'.data ∧
        (∀ a, WalkW st'.data bl a → ¬ σ'.own a) ∧
        (∀ b ∈ planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)],
          b ∈ σ'.live ∧ b ∉ bl) ∧
        CallBack k c hk false σ' bl st'.data ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp cp.hints.length [(g0 32, 4 * cp.prog.size)])) (planNew cp wit).1 pr
        (planNew cp wit).1.streams st'.data) ∧
        ∀ {rt : Runtime} {S threads : Nat} {r : RtState} {tb : Option GPowHdr} {Ev : DispatchEnv},
          S + segRunFrame = c.S → RtOpen rt (S + segRunFrame) σ' r tb st'.data →
          PoolIn Ev r (S + segRunFrame) threads bl st'.data →
          WalkMemPre (fixedKit (eoReadsOf c wb (planBufs (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) lp
            cp.hints.length [(g0 32, 4 * cp.prog.size)])) rowsHeld) rt (S + 2448) r (planNew cp wit).1 pr
            (callState (planPCx c cp.prog.size cp.hints wit g1 Es F ph pn hp) mf cp.prog.size v0 v1) [] .never
            bl tb st'.data) st := by
  obtain ⟨H, ss, ps, tm, hsv, g, hh, pt, pg, -, -, -, -, a5, hM, a7, -, hA⟩ := id h
  have hG := planGhosts hDs a5 hA.p
  refine (to_walk hpl hS.entry (BitVec.eq_of_toNat_eq a7) hM hA).mono fun st' ⟨hpc, hd, ⟨h9, hw⟩, st1, g', hg', hA1, hd1, hm1⟩ ↦ ?_
  obtain ⟨σ', bl, h1, hk', h2, h4, h5, h6, ⟨B0, Fo, b1, b2, b3, b4, b5⟩, h3⟩ := segRunPre_at hS hDs (fun _ _ _ _ _ ↦ id) hwf hins hK hmf h0 h32 hu h hd
  refine ⟨hpc, hd, h9, σ', bl, h1, hk', h2, h5, ⟨g', _, st1, B0, Fo, _, _, _, _, hA1, hm1, hd1, b1, b2, b3, b4, b5,
    planBlk_of' (hG.of hg') h0 (by omega) hL (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hK)⟩, h6,
    fun hSS hR hV ↦ (h3 hSS hR hV).walkMem ?_ ?_⟩
  · rw [h9]
    exact ⟨hw, h4.1⟩
  · rw [h9, hSS]
    exact h4

#guard_axioms segRunPre_at
#guard_axioms to_segRun
#guard_axioms to_walkMem

end

end ProverX64V3Clmul.Execute.ExecOnce
