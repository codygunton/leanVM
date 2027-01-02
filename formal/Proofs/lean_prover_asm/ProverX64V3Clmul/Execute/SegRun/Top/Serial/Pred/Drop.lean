module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Kit
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.DropCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.DropPred
public import ProverX64V3Clmul.Execute.SegRun.Top.Ghosts
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.DropCuts

/-!
# `segments::run`'s serial part (x86-64): the drop of the prediction, 1545 to 1589

`drop_pred`: from `DropPred` at any state `v`, the prediction's three `Vec`s freed, to `continue 'loops`
(`Leave.AgainAt` at 1589) with the pool's state.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre AgainAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Execute.SegmentsRun

public section

set_option Elab.async false

theorem dr0_ok : edgeOk2 [] dr0 dr1 13 wDr0.S0 limA = true ∧ callOk2 [] [] [] dr0 dr1 13 wDr0.S1 limA [] [] = true ∧
    (dr0.dirty ++ limA).all (covered [] [] dr0 dr1) = true := by decide +kernel

theorem dr1_ok : edgeOk2 [] dr1 dr2b 13 wDr1.S0 limA = true ∧
    callOk2 [] [] [] dr1 dr2 13 wDr1.S1 limA [] [] = true ∧
    (dr1.dirty ++ limA).all (covered [] [] dr1 dr2b) = true ∧
    (dr1.dirty ++ limA).all (covered [] [] dr1 dr2) = true := by decide +kernel

theorem dr2_ok : edgeOk2 [] dr2 dr2b 13 wDr2.S0 limA = true ∧
    (dr2.dirty ++ limA).all (covered [] [] dr2 dr2b) = true := by decide +kernel

theorem dr2b_ok : edgeOk2 [] dr2b dr4 13 wDr2b.S0 limA = true ∧
    callOk2 [] [] [] dr2b dr3 13 wDr2b.S1 limA [] [] = true ∧
    (dr2b.dirty ++ limA).all (covered [] [] dr2b dr4) = true ∧
    (dr2b.dirty ++ limA).all (covered [] [] dr2b dr3) = true := by decide +kernel

theorem dr3_ok : edgeOk2 [] dr3 dr4 13 wDr3.S0 limA = true ∧
    (dr3.dirty ++ limA).all (covered [] [] dr3 dr4) = true := by decide +kernel

theorem dr_regs : (wDr0.S1.reg .rsp = some (.ptr 0 0) ∧ wDr0.S1.reg .rdi = some (.var 208)) ∧
    (wDr1.S1.reg .rsp = some (.ptr 0 0) ∧ wDr1.S1.reg .rdi = some (.var 212)) ∧
    (wDr2b.S1.reg .rsp = some (.ptr 0 0) ∧ wDr2b.S1.reg .rdi = some (.var 215)) := by decide +kernel

variable [Host] {c : Ctx} {it : BitVec 64} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl own L1 L2 : List Region} {tb : Option GPowHdr} {σ : RtState} {A B : Cut2} {g : Nat → BitVec 64}
  {st st' st1 : MachineState}

/-- **The drop's machine**: the prediction's three `Vec`s and `frame1`'s buffer in the ghosts. -/
structure DropG (hc hd ha : VecHdr) (fb : List Region) (g : Nat → BitVec 64) : Prop where
  g207 : g 207 = hc.cap
  g208 : g 208 = hc.ptr
  g211 : g 211 = hd.cap
  g212 : g 212 = hd.ptr
  g214 : g 214 = ha.cap
  g215 : g 215 = ha.ptr
  flag : ((g 205).toNat % 256 = 0 ∧ ∃ b : Region, fb = [b] ∧ g 206 = b.1) ∨ ((g 205).toNat % 256 ≠ 0 ∧ fb = [])

/-- **The drop's walk**: from 1545 to 1589, the three blocks freed. -/
theorem drop_walk (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) {hc hd ha : VecHdr} {fb : List Region} (hg : DropG hc hd ha fb g)
    (h : PHeld c it w es bl (hc.block 8 ++ (hd.block 8 ++ (ha.block 48 ++ fb))) tb σ dr0 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c it w es bl fb tb σ' dr4 g st') st := by
  -- 1573: the arguments freed
  have k3 : ∀ {σ st}, PHeld c it w es bl fb tb σ dr3 g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c it w es bl fb tb σ' dr4 g st') st := fun {σ st} h ↦ by
    refine At2.walkB hp h.at2 wDr3 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ ⟨σ, (h.plain (B := dr4) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide) dr3_ok.1 dr3_ok.2).1⟩
  -- 1564: the arguments
  have k2b : ∀ {σ st}, PHeld c it w es bl (ha.block 48 ++ fb) tb σ dr2b g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c it w es bl fb tb σ' dr4 g st') st := fun {σ st} h ↦ by
    refine At2.walkB hp h.at2 wDr2b ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
    · have h0 := cap_zero (v := ha) hg.g214 hc'.1
      rw [block_nil h0, List.nil_append] at h
      exact .done _ ⟨σ, (h.plain (B := dr4) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide) dr2b_ok.1 dr2b_ok.2.2.1).1⟩
    · have h0 := cap_pos (v := ha) hg.g214 hc'.1
      exact (PHeld.freeVec (L1 := []) (B := dr3) hpre hL hfree h h0 rfl hm dr_regs.2.2.1 dr_regs.2.2.2 hg.g215 limA_fr
        (by decide) hpc rfl rfl rfl dr2b_ok.2.1 dr2b_ok.2.2.2).bind fun st2 ⟨σ', h2, _⟩ ↦ k3 h2
  -- 1563: the steps freed
  have k2 : ∀ {σ st}, PHeld c it w es bl (ha.block 48 ++ fb) tb σ dr2 g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c it w es bl fb tb σ' dr4 g st') st := fun {σ st} h ↦ by
    refine At2.walkB hp h.at2 wDr2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact k2b (h.plain (B := dr2b) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide) dr2_ok.1 dr2_ok.2).1
  -- 1551: the steps
  have k1 : ∀ {σ st}, PHeld c it w es bl (hd.block 8 ++ (ha.block 48 ++ fb)) tb σ dr1 g st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', PHeld c it w es bl fb tb σ' dr4 g st') st := fun {σ st} h ↦ by
    refine At2.walkB hp h.at2 wDr1 ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
    · have h0 := cap_zero (v := hd) hg.g211 hc'.1
      rw [block_nil h0, List.nil_append] at h
      exact k2b (h.plain (B := dr2b) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide) dr1_ok.1 dr1_ok.2.2.1).1
    · have h0 := cap_pos (v := hd) hg.g211 hc'.1
      exact (PHeld.freeVec (L1 := []) (B := dr2) hpre hL hfree h h0 rfl hm dr_regs.2.1.1 dr_regs.2.1.2 hg.g212 limA_fr
        (by decide) hpc rfl rfl rfl dr1_ok.2.1 dr1_ok.2.2.2).bind fun st2 ⟨σ', h2, _⟩ ↦ k2 h2
  -- 1545: iteration 2's cursors
  refine At2.walkB hp h.at2 wDr0 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := cap_zero (v := hc) hg.g207 hc'.1
    rw [block_nil h0, List.nil_append] at h
    exact k1 (h.plain (B := dr1) hpre hL rfl hm rfl rfl rfl hpc limA_fr (by decide) dr0_ok.1 dr0_ok.2.2).1
  · have h0 := cap_pos (v := hc) hg.g207 hc'.1
    exact (PHeld.freeVec (L1 := []) (B := dr1) hpre hL hfree h h0 rfl hm dr_regs.1.1 dr_regs.1.2 hg.g208 limA_fr
      (by decide) hpc rfl rfl rfl dr0_ok.2.1 dr0_ok.2.2).bind fun st2 ⟨σ', h2, _⟩ ↦ k1 h2

/-- The ghosts at 1545. -/
def dropGhosts (hc hd ha : VecHdr) (f : Nat) (b : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 207 then hc.cap else if j = 208 then hc.ptr else if j = 211 then hd.cap else if j = 212 then hd.ptr else
    if j = 214 then ha.cap else if j = 215 then ha.ptr else if j = 205 then BitVec.ofNat 64 f else
      if j = 206 then b else 0

/-- A frame's word of `n` bytes at a template's region 0. -/
theorem frame_bytes {d : DataMem} {o n v : Nat} (h : WordAt d (c.R + BitVec.ofNat 64 o) n v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < n) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) := by
  rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; abel, WordAt.byte h hi, LibcWitness.byteOf_eq, hx]

/-- **The prediction dropped** (1545 to 1589): from `DropPred` at any state `v`, to `continue 'loops`. -/
theorem drop_pred (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) {v : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
    (h : DropPred c v es' bl own σ tb st) (hE : ContE c v es') (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' fb, AgainAt c 1589 v es' bl fb σ' tb st' ∧
      PoolAt c σ' tb (bl ++ fb) st'.data.dmem) st := by
  obtain ⟨it, hsl⟩ := h.slots
  obtain ⟨p, hc, hd, ha, fb, hPr, hAr, hown, f, hf, hf0, hf1⟩ := h.pred
  have hfl : f < 256 := by
    have := hf.2 ▸ wordOf_lt_pow st.data.dmem (c.R + 7#64) 1
    simpa using this
  obtain ⟨b, hb⟩ : ∃ b : BitVec 64, WordAt st.data.dmem (c.R + BitVec.ofNat 64 48) 8 b.toNat ∧
      (f = 0 → ∃ r : Region, fb = [r] ∧ b = r.1) := by
    by_cases h0 : f = 0
    · obtain ⟨r, h1, h2⟩ := hf0 h0
      exact ⟨r.1, h2, fun _ ↦ ⟨r, h1, rfl⟩⟩
    · refine ⟨BitVec.ofNat 64 (wordOf st.data.dmem (c.R + BitVec.ofNat 64 48) 8), ⟨fun i hi ↦ ?_, ?_⟩,
        fun h' ↦ absurd h' h0⟩
      · rw [Prep.win_add]
        exact h.base.sofar.stack_mapped (Prep.win_stack h.base.sofar (a := 48 + i) (n := 1) (by omega)
          (self1 _))
      · exact (toNat_ofNat_wordOf8 _ _).symm
  set g := baseGhosts c it (dropGhosts hc hd ha f b) with hgd
  have hg : BaseG c it g := baseG_baseGhosts c it _
  have hgh : ∀ j, 45 ≤ j → g j = dropGhosts hc hd ha f b j := fun j hj ↦ baseGhosts_own hj
  have G : DropG hc hd ha fb g := by
    refine ⟨hgh 207 (by decide), hgh 208 (by decide), hgh 211 (by decide), hgh 212 (by decide),
      hgh 214 (by decide), hgh 215 (by decide), ?_⟩
    rw [hgh 205 (by decide), hgh 206 (by decide)]
    show ((BitVec.ofNat 64 f).toNat % 256 = 0 ∧ ∃ b' : Region, fb = [b'] ∧ b = b'.1) ∨
      ((BitVec.ofNat 64 f).toNat % 256 ≠ 0 ∧ fb = [])
    by_cases h0 : f = 0
    · exact .inl ⟨by rw [h0]; rfl, hb.2 h0⟩
    · refine .inr ⟨?_, hf1 h0⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hfl (by decide)), Nat.mod_eq_of_lt hfl]
      exact h0
  have hb0 : (dr0.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (dr0.regions g)[0]? = _ by
      rw [Merge.regions_of (rest := []) hg (List.append_nil _).symm]; rfl)
  have hcv := hPr.cursors
  have hdv := hPr.dcurs
  have hav := hAr.hdr
  have hA : At2 c.k c.m0 frameSize (Out c) NoH dr0 (fun _ _ ↦ True) g st c.rel := by
    refine at2_of_base h.base hL hg hsl (C := dr0) (rs := []) (al := []) (ro := []) (born := []) (vregs := [])
      (labs := []) (bnds := []) (dty := []) rfl (fun _ hr ↦ absurd hr List.not_mem_nil)
      (fun _ hr ↦ absurd hr List.not_mem_nil) (fun x hx j hj ↦ ?_) (fun _ hr ↦ absurd hr List.not_mem_nil)
      (fun _ hr ↦ absurd hr List.not_mem_nil) (fun _ hr ↦ absurd hr List.not_mem_nil)
      (fun _ hr ↦ absurd hr List.not_mem_nil) (fun r b n hr hb ↦ ?_) trivial
    · simp only [dropW, List.mem_cons, List.not_mem_nil, or_false] at hx
      have e1 : ∀ (j : Nat), 45 ≤ j → (Sym.var j).eval (dr0.envAt c.k g st.data) = dropGhosts hc hd ha f b j :=
        fun j hj ↦ hgh j hj
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;>
        rw [hb0, e1 _ (by decide)]
      · exact frame_bytes (o := 328) hcv.1 rfl hj
      · exact frame_bytes (o := 336) (by have := hcv.2.1; rwa [BitVec.add_assoc] at this) rfl hj
      · exact frame_bytes (o := 360) (by have := hdv.1; rwa [BitVec.add_assoc] at this) rfl hj
      · exact frame_bytes (o := 368) (by have := hdv.2.1; rwa [BitVec.add_assoc, BitVec.add_assoc] at this) rfl hj
      · exact frame_bytes (o := 384) hav.1 rfl hj
      · exact frame_bytes (o := 392) (by have := hav.2.1; rwa [BitVec.add_assoc] at this) rfl hj
      · exact frame_bytes (o := 7) hf (by
          show (BitVec.ofNat 64 f).toNat = f
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hfl (by decide))]) hj
      · exact frame_bytes (o := 48) hb.1 rfl hj
    · rw [Merge.regions_of (rest := []) hg (List.append_nil _).symm, List.map_nil, List.append_nil,
        List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at hb
      cases hb
  have hown' : own = hc.block 8 ++ (hd.block 8 ++ (ha.block 48 ++ fb)) := by
    rw [hown]; simp only [List.append_assoc]
  subst hown'
  have hH : PHeld c it v (c.es0 ++ es') bl (hc.block 8 ++ (hd.block 8 ++ (ha.block 48 ++ fb))) tb σ dr0 g st :=
    ⟨hA, hg, h.base.df, h.base.sofar, h.ownApart, hP, going_of_pre h.pre⟩
  refine (drop_walk hp hpre hL hfree G hH).mono fun st' ⟨σ', h4⟩ ↦ ⟨σ', fb, ?_, h4.core.site⟩
  have hr' : dr4.rs = baseRs ++ [] := (List.append_nil _).symm
  have e205 : (Sym.var 205).eval (dr4.envAt c.k g st'.data) = g 205 := rfl
  have e206 : (Sym.var 206).eval (dr4.envAt c.k g st'.data) = g 206 := rfl
  refine
    { site := .inl rfl
      base := base_of_at2 h4.at2 (rs := []) (al := []) (ro := []) (born := []) (vregs := []) (ret := 0) (labs := [])
        (bnds := []) (dty := []) rfl hL h4.df h4.core.sofar
      pre := h4.core.pre hpre hL
      off := .of_sofar h4.core.sofar
      slots := ⟨it, sc_headSlots h4.at2 (rs := []) (al := []) (ro := []) (born := []) (vregs := []) (ret := 0)
        (labs := []) (bnds := []) (dty := []) rfl h4.baseG⟩
      cont := h.cont
      contE := hE
      flag := ⟨_, h4.word hr' (o := 7) (n := 1) (v := .var 205) (by decide), ?_⟩
      ptr := fun _ b hb ↦ ?_
      disj := h4.core.apart }
  · rw [e205]
    rcases G.flag with ⟨h0, b, h1, h2⟩ | ⟨h0, h1⟩
    · refine .inr ⟨by simpa using h0, b, h1, ?_⟩
      rw [← h2, ← e206]
      exact h4.word8 hr' (o := 48) (v := .var 206) (by decide)
    · exact .inl ⟨by simpa using h0, h1⟩
  · have e12 : reg st'.data .r12 = g 206 := h4.at2.m.regs .r12 (.var 206) (by decide)
    rcases G.flag with ⟨-, b', h1, h2⟩ | ⟨-, h1⟩
    · rw [h1, List.mem_singleton] at hb
      rw [e12, h2, hb]
    · rw [h1] at hb
      cases hb

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
