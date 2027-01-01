module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2
public import ProverX64V3Clmul.Execute.SegRun.Args.EntryStep
public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.ExecOnce.GPowCopy
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2

/-!
# `segments::run`'s serial part (x86-64): the arguments' `grow_one` in `predict`

`args_grow`: from the call at 984 with a full `Vec`, `RawVec<(u32, Cell, F64)>::grow_one`'s contract (`GrowOneAbortFor`,
48-byte elements: at most `2 ^ 16` of them, so its only stop is a failed allocation), to its return (985, `agG`): the `Vec`'s header new, its elements the same, its old block given back.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Hints (wordAt_of_copy inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt)
open ProverX64V3Clmul.Execute.SegRun.Args (word_of)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open LeanVM.Parameters (K)

@[expose] public section

/-- `RawVec<(u32, Cell, F64)>` (`lean_vm_core`)'s `grow_one`. -/
def argGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf6SourceNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EE8grow_oneBR_"

/-- `ag` with the return address of its walk's call. -/
def ag' : Cut2 := { ag with ret := 985 }

/-- **An argument found**, in the ghosts: iteration 2's cell (184, 185, 183, 170, 186) and the ratio (177). -/
structure ArgG (k2 : Cell) (r : K) (g : Nat → BitVec 64) : Prop where
  x0 : g 184 = k2.word.c0.lane.toBitVec
  x1 : g 185 = k2.word.c1.lane.toBitVec
  x2 : g 183 = k2.word.c2.lane.toBitVec
  n : g 170 = BitVec.ofNat 64 k2.count
  lt : k2.count < 2 ^ 32
  st : k2.state = .written
  s : b8 (g 186) = 2
  r : g 177 = r.lane.toBitVec

/-- The ghosts of `ArgG`, the offset and the cursor. -/
def argGh : List Nat := [156, 157, 170, 177, 183, 184, 185, 186]

/-- The call's own writes. -/
def limG : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 539)]

/-- The call's ghosts: the old pointer. -/
def σG : List (Nat × Sym) := [(178, .var 151)]
def rmG : List (Nat × Nat × Nat) := [(0, 1032, 150), (0, 1040, 151)]

end

public section

theorem grow_ok : callOk2 σG [] rmG ag' agG 13 wAg.S1 limA [(0, 1032, 1048)] [] = true ∧
    (ag'.dirty ++ limA ++ [(0, 1032, 1048)]).all (covered σG (exOf [] rmG) ag' agG) = true ∧
    writesWithin wAg.S1 limG = true ∧ wAg.S1.reg .rsp = some (.ptr 0 0) ∧ wAg.S1.reg .rdi = some (.ptr 0 1032) := by
  decide +kernel

theorem ArgG.congr {k2 : Cell} {r : K} {g g' : Nat → BitVec 64} (h : ArgG k2 r g) (hg : ∀ j ∈ argGh, g' j = g j) :
    ArgG k2 r g' :=
  ⟨(hg 184 (by decide)).trans h.x0, (hg 185 (by decide)).trans h.x1, (hg 183 (by decide)).trans h.x2,
    (hg 170 (by decide)).trans h.n, h.lt, h.st, by rw [hg 186 (by decide)]; exact h.s, (hg 177 (by decide)).trans h.r⟩

/-- The arguments are at most the offsets done. -/
theorem predTo_len {X : PredX} {a1 a2 : Start} : ∀ {o : Nat} {a : List Arg}, predTo X a1 a2 o = some a → a.length ≤ o
  | 0, a, h => by
    have : some [] = some a := h
    rw [← Option.some.inj this]
    exact Nat.le_refl _
  | o + 1, a, h => by
    have h' : ((predTo X a1 a2 o).bind fun args ↦ (predictOffset X.u.1 a1 a2 X.f1 o).map fun x ↦ args ++ x.toList) =
        some a := by
      rw [← h]
      unfold predTo
      rw [List.range_succ, List.foldl_append]
      rfl
    obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h2
    have := predTo_len hb
    rw [List.length_append]
    have hx : x.toList.length ≤ 1 := by cases x <;> simp
    omega

/-- A cell copied with its block. -/
theorem cell_of_copy {d d' : DataMem} {p p' : BitVec 64} {N x : Nat} {k : Cell}
    (hc : BytesAt d' p' (bytesOf d p N)) (h : CellAt d (p + BitVec.ofNat 64 x) k) (hx : x + 32 ≤ N) :
    CellAt d' (p' + BitVec.ofNat 64 x) k := by
  have e : ∀ (q : BitVec 64) (m : Nat), q + BitVec.ofNat 64 x + BitVec.ofNat 64 m = q + BitVec.ofNat 64 (x + m) :=
    fun q m ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨wordAt_of_copy hc h.c0 (by omega), ?_, ?_, ?_, ?_⟩
  · have := h.c1; rw [e _ 8] at this ⊢; exact wordAt_of_copy hc this (by omega)
  · have := h.c2; rw [e _ 16] at this ⊢; exact wordAt_of_copy hc this (by omega)
  · have := h.count; rw [e _ 24] at this ⊢; exact wordAt_of_copy hc this (by omega)
  · have := h.state; rw [e _ 28] at this ⊢; exact wordAt_of_copy hc this (by omega)

/-- `realloc`'s and `grow_one`'s live blocks: one block for another. -/
theorem liveSwap_of_erase {σ σ' : RtState} {v v' : VecHdr} {n : Nat} (hnd : σ.live.Nodup)
    (h : σ'.live = v'.block n ++ (v.block n).foldl List.erase σ.live) : LiveSwap σ σ' (v.block n) (v'.block n) := by
  intro b
  rw [h, List.mem_append]
  by_cases h0 : v.cap = 0
  · rw [block_nil h0]
    simp only [List.foldl_nil, List.not_mem_nil, not_false_eq_true, and_true]
    tauto
  · rw [block_one h0]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    rw [hnd.mem_erase_iff]
    tauto

/-- One block is apart from no other. -/
theorem block_disjoint {v : VecHdr} {n : Nat} (h : ∀ b ∈ v.block n, NoWrap b.1 b.2) : Disjoint (v.block n) := by
  refine ⟨h, ?_⟩
  by_cases h0 : v.cap = 0
  · rw [block_nil h0]; exact List.Pairwise.nil
  · rw [block_one h0]; exact List.pairwise_singleton _ _

variable [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st st1 : MachineState} {k2 : Cell} {r : K}

omit [Host] in
/-- The own blocks around the arguments'. -/
theorem own_split (X : PredX) (g : Nat → BitVec 64) : predOwn X g =
    ((⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8) ++
      ((⟨g 150, g 151⟩ : VecHdr).block 48 ++ ((⟨g 64, g 65⟩ : VecHdr).block 8 ++ [(g 90, 32 * X.f1.length)])) := by
  unfold predOwn; simp only [List.append_assoc]

omit [Host] in
/-- The cursors', the steps' and `frame1`'s blocks are apart from the arguments'. -/
theorem own_off {bl : List Region} (hap : Disjoint (bl ++ predOwn X g)) :
    ∀ b ∈ (⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8 ++ [(g 90, 32 * X.f1.length)],
      b ∈ bl ++ predOwn X g ∧ ∀ y ∈ (⟨g 150, g 151⟩ : VecHdr).block 48,
        Apart b.1 b.2 y.1 y.2 ∧ y ∈ bl ++ predOwn X g := by
  intro b hb
  rw [own_split] at hap ⊢
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp (List.pairwise_append.mp hap.2).2.1
  obtain ⟨-, -, h4⟩ := List.pairwise_append.mp h2
  simp only [List.mem_append] at hb
  refine ⟨by simp only [List.mem_append]; tauto, fun y hy ↦ ⟨?_, by simp only [List.mem_append]; tauto⟩⟩
  rcases hb with hb | hb
  · exact h3 b (List.mem_append.mpr hb) y (List.mem_append_left _ hy)
  · exact ProverX64V3Clmul.KeccakGkr.apart_symm (h4 y hy b (List.mem_append_right _ hb))

/-- `grow_one`'s precondition at the call. -/
theorem args_grow_pre (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X) (h : AtP c X ag' o a σ g st)
    (hm : Match (ag'.envAt c.k g st.data) wAg.S1 st1.data) (hfull : (g 150).toNat = a.length) :
    reg st1.data .rdi = c.R + BitVec.ofNat 64 1024 ∧
      GrowOnePreFor 48 c.rt (c.S + walkFrame) σ ⟨g 150, g 151⟩ st1.data ∧ GrowFits 48 ⟨g 150, g 151⟩ := by
  obtain ⟨hrsp1, hc1, hdf1, hs1, hk1⟩ := h.held.atCall hpre hL (ra := []) rfl hm grow_ok.2.2.2.1 (by
    have := grow_ok.1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2) limA_fr limA_64
  have h0 := region0 h.held.baseG (A := ag') (rest := []) rfl
  have hlf := Prep.leaf_of h.held.at2 h0 h.held.core.sofar hm grow_ok.2.2.1 (by decide : FrLim limG)
  have hso := hc1.sofar
  have hrdi : reg st1.data .rdi = c.R + BitVec.ofNat 64 1024 := by
    refine (hm.regs .rdi _ grow_ok.2.2.2.2).trans ?_
    show (ag'.envAt c.k g st.data).base 0 + BitVec.ofInt 64 1032 = _
    rw [Env.base_eq (show (ag'.envAt c.k g st.data).regions[0]? = _ from h0)]
    exact Merge.frame_add c 1024
  -- the header, still in the frame
  have hw : ∀ {x : Nat} {v : BitVec 64}, 1024 ≤ x → x + 8 ≤ 2448 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 x) 8 v.toNat →
      WordAt st1.data.dmem (c.R + BitVec.ofNat 64 x) 8 v.toNat := fun {x v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hlf.frame (x + i) (by omega) fun q hq ↦ ?_
    simp only [limG, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> omega
  have w1 := hw (x := 1024) (by decide) (by decide) (h.held.word8 (ra := []) rfl (o := 1024) (v := .var 150) (by decide))
  have w2 := hw (x := 1032) (by decide) (by decide) (h.held.word8 (ra := []) rfl (o := 1032) (v := .var 151) (by decide))
  have hlen : a.length ≤ 2 ^ 16 := by
    have := predTo_len h.loop.args
    have := h.loop.oLt
    have := hM.f1Low
    omega
  have hbo : ∀ b ∈ (⟨g 150, g 151⟩ : VecHdr).block 48, b ∈ X.bl ++ predOwn X g := fun b hb ↦ by
    unfold predOwn; simp only [List.mem_append]; tauto
  have hbl : ∀ b ∈ (⟨g 150, g 151⟩ : VecHdr).block 48, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (hbo b hb)
  have hfr : ∀ p, InRange (c.R + BitVec.ofNat 64 1024) 16 p → scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
    Prep.win_stack hso (by decide) hp
  have hrt := hso.rtPre
  have hstk : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 (c.S + walkFrame)) (c.S + walkFrame + 8) p →
      scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
    scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hp))
  have hR := Prep.win_toNat hL (o := 1024) (by decide)
  have hap : Apart (c.R + BitVec.ofNat 64 1024) 16 (rspOf st1.data - BitVec.ofNat 64 (c.S + walkFrame))
      (c.S + walkFrame + 8) := by
    have hn := (hso.rtPre_callee hrsp1).1.1
    unfold Apart
    rw [KeccakGkr.toNat_sub_of_le hn, hR, ← hrsp1]
    omega
  refine ⟨hrdi, ⟨hso.callRule hL hrsp1 hdf1, hso.rtPre_callee hrsp1, ?_, ?_, fun b hb ↦ ?_, ⟨fun b hb ↦ ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [hrdi]
    exact ⟨w1, by rw [BitVec.add_assoc]; exact w2⟩
  · show 48 * (g 150).toNat < 2 ^ 63
    omega
  · have hl := hbl b hb
    exact ⟨hl, fun i hi ↦ (hso.live_safe hl (inRange_off0 hi)).1.2, (hso.apart.2.2 b hl).2.1⟩
  · rw [hrdi] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Prep.win_noWrap hL (a := 1024) (n := 16) (by decide) (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb
      · have hst := (hso.rtPre_callee hrsp1).1
        exact stk_noWrap hst.1 hst.2.1
      · exact (hso.apart.2.2 b (hbl b hb)).2.1
  · rw [hrdi]
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hap
      · exact apart_of_inRange (n := 16) (by decide) (hc1.pos (hbo b hb)) fun p h1 h2 ↦
          (hso.live_safe (hbl b hb) h2).2 (hfr p h1)
    · exact apart_of_inRange (n := c.S + walkFrame + 8) (Nat.succ_pos _) (hc1.pos (hbo b hb)) fun p h1 h2 ↦
        (hso.live_safe (hbl b hb) h2).2 (hstk p h1)
    · exact (block_disjoint fun b hb ↦ (hso.apart.2.2 b (hbl b hb)).2.1).2
  · rw [hrdi]
    rintro p ⟨b, hb, hin⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hrt.2.2.2.1 p (hfr p hin)
  · rw [hrdi]
    exact fun l hl i hi hc ↦ hrt.2.2.2.2.2 l hl i hi (hfr _ hc)
  · show 48 * max (2 * (g 150).toNat) 4 + 8 ≤ 2 ^ 63
    omega

/-- **The arguments' `Vec` grown.** -/
theorem args_grow (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X)
    (hgrow : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame)) (h : AtP c X ag' o a σ g st)
    (hA : ArgG k2 r g) (hm : Match (ag'.envAt c.k g st.data) wAg.S1 st1.data)
    (hpc : Stop.Ok (ag'.envAt c.k g st.data) c.k st1 (.call argGrowOneSym 985)) (hfull : (g 150).toNat = a.length) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ σ' g', AtP c X agG o a σ' g' st2 ∧ ArgG k2 r g' ∧
      a.length < (g' 150).toNat) ∨ AllocAbort st2) st1 := by
  obtain ⟨hrdi, hP⟩ := args_grow_pre hpre hL hM h hm hfull
  obtain ⟨hrsp1, hc1, hdf1, hs1, hk1⟩ := h.held.atCall hpre hL (ra := []) rfl hm grow_ok.2.2.2.1 (by
    have := grow_ok.1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2) limA_fr limA_64
  have hl1 : LoopD c X o a g st1.data.dmem :=
    h.loop.move hL h.held.core hs1 (fun _ _ ↦ rfl) h.loop.oLt h.loop.g156 h.loop.g157 h.loop.args
  have hso := hc1.sofar
  have h' : PHeld c X.it X.u (c.es0 ++ X.es') X.bl (predOwn X g) X.tb σ ag' g st := h.held
  have hc1' := hc1
  rw [own_split X g] at h' hc1'
  let W : MachineData → VecHdr := fun m ↦ ⟨word m.dmem (c.R + BitVec.ofNat 64 1024), word m.dmem (c.R + BitVec.ofNat 64 1032)⟩
  have hW : ∀ {m : MachineData} {v : VecHdr}, RawVecAt m.dmem (c.R + BitVec.ofNat 64 1024) v → W m = v := fun {m v} hv ↦ by
    have e1 := word_of hv.1
    have e2 := word_of hv.2
    rw [BitVec.add_assoc] at e2
    have t : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [t] at e1 e2
    show (⟨_, _⟩ : VecHdr) = v
    rw [e1, show (1032 : Nat) = 1024 + 8 from rfl, BitVec.ofNat_add, e2]
  refine (h'.call hpre hL (bs := (⟨g 150, g 151⟩ : VecHdr).block 48)
    (own' := fun m ↦ ((⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8) ++
      ((W m).block 48 ++ ((⟨g 64, g 65⟩ : VecHdr).block 8 ++ [(g 90, 32 * X.f1.length)])))
    (B := agG) rfl (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hm grow_ok.2.2.2.1 limA_fr limA_64
    hpc (hgrow σ ⟨g 150, g 151⟩) hP rfl rfl rfl rfl (σs := σG) (res := []) (resM := rmG) (clim := [(0, 1032, 1048)])
    (by decide) (by decide) grow_ok.1 grow_ok.2.1
    (G := fun p ↦ InRange (reg st1.data .rdi) 16 p ∨ InRegions ((⟨g 150, g 151⟩ : VecHdr).block 48) p)
    (fun p hp ↦ hp.imp_left fun hp ↦ ?_) fun st2 hq ↦ ?_).mono fun st2 h2 ↦ h2.imp_left ?_
  · rw [hrdi] at hp
    have e1 := Prep.win_toNat hL (o := 1024) (by decide)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) (by decide)), e1] at hp
    refine ⟨(0, 1032, 1048), List.mem_singleton_self _, c.R - 8#64, 2456, region0 h.held.baseG (A := ag') (rest := []) rfl, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
  · obtain ⟨σ', v, hrel, hraw, hcap, -, -, hBL, -, hlive, hmoved, hno, -, hhole, hdf⟩ := hq
    rw [hrdi] at hrel hraw hno
    have hWv := hW hraw
    refine ⟨σ', by rw [hrdi]; exact hrel, hdf, ?_⟩
    rw [hWv]
    refine hc1'.swap hpre hL hrsp1 (fun p hp ↦ hp) hrel (fun p hp ↦ ?_) hhole
      (block_disjoint fun b hb ↦ (hBL b hb).2.2) (fun b hb ↦ ?_)
      (liveSwap_of_erase (nodup_live hso.apart) hlive)
    · rcases hrel.2.2.2.2.1 p hp with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h1⟩)
      · exact .inr (.inr h1)
    · rcases hmoved with e | h1
      · rw [e] at hb; exact .inl hb
      · exact .inr (h1 b hb)
  · rintro ⟨σ', h3, hq, hs⟩
    obtain ⟨-, v, -, hraw, hcap, -, -, -, hbytes, -, -, -, -, -, -⟩ := hq
    rw [hrdi] at hraw
    have hWv := hW hraw
    have hg : ∀ j ∈ endGh ++ [152, 153, 154, 155] ++ argGh,
        gC σG [] rmG (ag'.envAt c.k g st.data) st2.data j = g j := fun j hj ↦ by
      have hd : ∀ j ∈ endGh ++ [152, 153, 154, 155] ++ argGh, (exOf [] rmG).contains j = false ∧ sv σG j = .var j := by
        decide +kernel
      rw [gC_gok _ _ _ _ _ j (hd j hj).1, (hd j hj).2]
      rfl
    have hb0 : (ag'.envAt c.k g st.data).base 0 = c.R - 8#64 :=
      Env.base_eq (show (ag'.envAt c.k g st.data).regions[0]? = _ from region0 h.held.baseG (A := ag') (rest := []) rfl)
    have g150 : gC σG [] rmG (ag'.envAt c.k g st.data) st2.data 150 = v.cap := by
      show word st2.data.dmem ((ag'.envAt c.k g st.data).base 0 + BitVec.ofNat 64 1032) = _
      rw [hb0, Merge.frame_add c 1024]
      exact congrArg VecHdr.cap hWv
    have g151 : gC σG [] rmG (ag'.envAt c.k g st.data) st2.data 151 = v.ptr := by
      show word st2.data.dmem ((ag'.envAt c.k g st.data).base 0 + BitVec.ofNat 64 1040) = _
      rw [hb0, Merge.frame_add c 1032]
      exact congrArg VecHdr.ptr hWv
    generalize gC σG [] rmG (ag'.envAt c.k g st.data) st2.data = g' at *
    have hE : ∀ j ∈ endGh, g' j = g j := fun j hj ↦ hg j (List.mem_append_left _ (List.mem_append_left _ hj))
    have hown : ((⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8) ++
        ((W st2.data).block 48 ++ ((⟨g 64, g 65⟩ : VecHdr).block 8 ++ [(g 90, 32 * X.f1.length)])) = predOwn X g' := by
      rw [own_split X g', hWv, g150, g151, hE 108 (by decide), hE 109 (by decide), hE 141 (by decide), hE 140 (by decide),
        hE 64 (by decide), hE 65 (by decide), hE 90 (by decide)]
    have h3' : PHeld c X.it X.u (c.es0 ++ X.es') X.bl (predOwn X g') X.tb σ' agG g' st2 := hown ▸ h3
    have hba : ∀ y ∈ (⟨g 150, g 151⟩ : VecHdr).block 48, y ∈ X.bl ++ predOwn X g := fun y hy ↦ by
      unfold predOwn; simp only [List.mem_append]; tauto
    have hoff := own_off (X := X) (g := g) h.held.core.apart
    have hlen : a.length ≤ v.cap.toNat := by
      have : v.cap.toNat = max (2 * (g 150).toNat) 4 := hcap
      omega
    have hel : ∀ i < a.length, 48 * i + 48 ≤ 48 * (g 150).toNat := fun i hi ↦ by omega
    refine ⟨σ', g', ⟨h3', ?_⟩, hA.congr fun j hj ↦ hg j (List.mem_append_right _ hj), ?_⟩
    · exact
        { ghosts := h.loop.ghosts.congr hE
          data := h.loop.data.move h.loop.ghosts h.held.core hs hoff fun j hj ↦ hE j (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl <;> decide)
          oLt := h.loop.oLt
          g156 := (hg 156 (by decide)).trans h.loop.g156
          g157 := by rw [hg 157 (by decide), hE 90 (by decide)]; exact h.loop.g157
          args := h.loop.args
          aLen := (hg 152 (by decide)).trans h.loop.aLen
          aCap := by rw [g150]; exact hlen
          aEl := by
            rw [g151]
            exact ⟨fun i hi ↦ cell_of_copy hbytes (hl1.aEl.cell i hi) (by have := hel i hi; show _ ≤ 48 * (g 150).toNat; omega),
              fun i hi ↦ wordAt_of_copy hbytes (hl1.aEl.off i hi) (by have := hel i hi; show _ ≤ 48 * (g 150).toNat; omega),
              fun i hi ↦ wordAt_of_copy hbytes (hl1.aEl.ratio i hi) (by have := hel i hi; show _ ≤ 48 * (g 150).toNat; omega)⟩
          g153 := by rw [hg 153 (by decide)]; exact h.held.core.maWord hL hs hba (x := 736) (by decide) h.loop.g153
          g154 := by rw [hg 154 (by decide)]; exact h.held.core.maWord hL hs hba (x := 8) (by decide) h.loop.g154
          g155 := by rw [hg 155 (by decide)]; exact h.held.core.maWord hL hs hba (x := 16) (by decide) h.loop.g155 }
    · rw [g150]
      have : v.cap.toNat = max (2 * (g 150).toNat) 4 := hcap
      omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
