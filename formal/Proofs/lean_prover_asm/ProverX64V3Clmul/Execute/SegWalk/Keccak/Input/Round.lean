module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Solid

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the push to the rounds

`push_rounds`: from the push's state (5749, `AtPush`), the walk `wP` stores the lanes as
`keccak_steps`' new element (`hk2.ptr + 200 len`, `laneElA`) and its length one more; at 5769 the
rounds' state (`Rounds` of the lanes): the step from the entry with `keccak_steps`' block among the
run's (`opStep_of_push`), the machine on its segment under `σ2`, `keccak_steps` one element longer
(`LanesStep`) and apart from what the contract keeps it from (`Solid`, `blk2_apart`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters (K)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk2 : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 σ2 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

omit [Host] in
/-- **A word a walk wrote** at `b + o`, `b` its region `r`'s base: the stored value's. -/
theorem write_word [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r o sz : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, sz)) (ho : o + 8 ≤ sz)
    {e : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (e, i)) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) 8 (e.eval env).toNat := by
  have hB := hm.bytesAt_write hb (n := 8) ho hw
  exact ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hB i (by simpa using hi)
    simpa using this

omit [Host] in
/-- `lOk`'s ranges lie in the handler's writes. -/
theorem lOk_ok : fwOk lOk = true := by decide +kernel

/-- **The lanes' push** (5749 to 5769): `Rounds` of the lanes. -/
theorem push_rounds (hpl : KOn ρ k c la) (H : OpPre c) (P : LanesPre c la hk ks)
    {out : Nat} {reads : List (K × K)} {cs : List Nat} (M : ReadsDone c la hk out reads cs s m)
    (hS : StepAt c hk s m σ1 h1 tb1) (hrm : Room ρ s 1 1) (hlaW : WordAt c.m0.dmem (c.R + 1328#64) 8 la.toNat)
    {lanes : KeccakState} {fill : UInt64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 5749))
    (A : AtPush c σ1 m la hk ks lanes fill.toNat σ2 hk2 st.data) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 5769) ∧
      Rounds c la hk ks lanes out (cs, fill) s lanes st'.data) st := by
  obtain ⟨hs0, hra, hOn, hF, hlk, hro, hbl, hap⟩ := hS
  have hrsp : rspOf m = c.R := M.rsp
  obtain ⟨hS8, htop, e8⟩ := nums H
  have hla0 : LiveApart σ1 m.dmem := hOn.rt.2.2.1
  have hnwOld : ∀ q ∈ hk.block lanesBytes, NoWrap q.1 q.2 := fun q hq ↦ (P.live q hq).2.2
  have hpos2 := blk_pos A.live
  have hfr := fresh_of_handed A.handed (G := InRegions (hk.block lanesBytes)) fun _ h ↦ h
  have b2 : ∀ {x : Region}, SolidO σ1 m hk x → ∀ b ∈ hk2.block lanesBytes,
      Apart b.1 b.2 x.1 x.2 := fun hx ↦ blk2_apart hfr hnwOld hpos2 hx
  have hsla := solid_la H P M.toMid hs0
  have hsF := solid_frame P hF
  -- The new element: `200 len` bytes into the block.
  have hL200 : lanesBytes = 200 := rfl
  have hblk2 : (hk2.ptr, lanesBytes * hk2.cap.toNat) ∈ hk2.block lanesBytes := by
    unfold VecHdr.block
    split
    · next h0 => have := A.room; rw [h0] at this; simp at this
    · exact List.mem_singleton_self _
  have hcapP : lanesBytes * ks.size + 200 ≤ lanesBytes * hk2.cap.toNat := by
    have := A.room; rw [hL200]; omega
  obtain ⟨-, hmB, hnwB⟩ : _ ∧ Mapped st.data.dmem hk2.ptr (lanesBytes * hk2.cap.toNat) ∧
      NoWrap hk2.ptr (lanesBytes * hk2.cap.toNat) := A.live _ hblk2
  set elA := hk2.ptr + BitVec.ofNat 64 (lanesBytes * ks.size) with helA
  obtain ⟨hnwE, heE⟩ : NoWrap elA 200 ∧ elA.toNat = hk2.ptr.toNat + lanesBytes * ks.size :=
    RowKit.nw_sub (o := lanesBytes * ks.size) (len := 200) hnwB hcapP (by decide)
  have hmE : Mapped st.data.dmem elA 200 := fun i hi ↦ by
    rw [helA, addr_off]; exact hmB _ (by omega)
  have helin : ∀ p, InRange elA 200 p → InRange hk2.ptr (lanesBytes * hk2.cap.toNat) p :=
    fun p hp ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwE, heE] at hp
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]
      omega
  have hbE : ∀ {x : Region}, SolidO σ1 m hk x → Apart elA 200 x.1 x.2 := fun hx ↦
    RowKit.apart_sub hnwB hcapP (by decide) (b2 hx _ hblk2)
  -- From `m` to the push.
  have keepD : ∀ p, ¬ σ1.own p → ¬ FrOff c lOk p → ¬ InRange la 16 p →
      ¬ InRegions (hk.block lanesBytes) p → (m.dmem.get? p).isSome →
      st.data.dmem.get? p = m.dmem.get? p := fun p h1 h2 h3 h4 h5 ↦
    A.frame.get_eq h1 (fun h ↦ h.elim h2 h3) h4 h5
  have hlaF : Apart la 24 (frameReg c.R).1 (frameReg c.R).2 := P.frame _ List.mem_cons_self
  have notLaF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ InRange la 24 p :=
    fun p hp hl ↦ not_inRange_of_apart' P.noWrap hsF.nw hlaF hl hp
  have notOldF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p →
      ¬ InRegions (hk.block lanesBytes) p := fun p hp ⟨q, hq, hin⟩ ↦
    not_inRange_of_apart' (hnwOld q hq) hsF.nw (P.frame q (List.mem_cons_of_mem _ hq)) hin hp
  have la16 : ∀ {p}, InRange la 16 p → InRange la 24 p := fun hp ↦
    ProverX64V3Clmul.Execute.LoopEnv.inRange_mono (by decide) hp
  have frameKeepD : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ FrOff c lOk p →
      st.data.dmem.get? p = m.dmem.get? p := fun p hp hn ↦
    keepD p (hsF.byte p hp).1 hn (fun h ↦ notLaF p hp (la16 h)) (notOldF p hp) (hsF.byte p hp).2
  have frameWordD : ∀ {o n v : Nat}, o + n ≤ 2800 → 0 < n → avoids lOk o n = true →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun {o n v} hon hn hA hw ↦
    hw.of_agree fun i hi ↦ by
      have hin := inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi
      exact frameKeepD _ ((Arith.frame_range H.toHFrame hn hon).2.2 _ hin) (fr_avoid H hon hn hA hin)
  have hlaD : WordAt st.data.dmem (c.R + BitVec.ofNat 64 1328) 8 la.toNat :=
    frameWordD (by decide) (by decide) (by decide)
      (mid_word H M.toMid (by decide) (by decide) (by decide) hlaW)
  have hmla : Mapped st.data.dmem la 24 := fun i hi ↦
    A.kept _ (lanes_mapped P M.toMid (.inl (inRange_off0 hi)))
  -- The push's walk (`wP`).
  set env := cPush.envAt k (gI c.R la elA) st.data with henv
  have hb1 : env.base 1 = la := Env.base_eq (b := la) (n := 24) rfl
  have hel : laneElA.eval env = elA := by
    show BinOp.apply .add .W64 (env.load 1 8 8)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 200)) = _
    rw [LoopEnv.load_of_wordAt hb1 A.hdr.2.1, show st.data.regs.get64 .rbx = reg st.data .rbx from rfl,
      A.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.ofNat_mul, helA, hL200, Nat.mul_comm]
  have hm : Match env cPush.S st.data := match_push A.rsp hlaD hel
  have hwf : env.WFRo := wf_push ⟨fun i hi ↦ A.kept _ (hF.mapped i hi), hF.noWrap⟩ hmla
    P.noWrap hmE hnwE (apart_symm hlaF) (apart_symm (hbE hsF)) (apart_symm (hbE hsla))
  obtain ⟨hwwP, hrspP, hr15P, hlenP, helP⟩ := p_leaf
  -- The machine's footprint, none of the push's writes.
  have hlo := lanes_off H P hs0 (List.mem_cons_self (a := (la, 24)) (l := hk.block lanesBytes))
  have notFootLa : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ InRange la 24 p :=
    fun p hp hl ↦ foot_off hOn P.noWrap hlo.1 hlo.2.1 hlo.2.2 hl hp
  have notFootOld : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p →
      ¬ InRegions (hk.block lanesBytes) p := fun p hp ⟨q, hq, hin⟩ ↦ by
    have h := lanes_off H P hs0 (List.mem_cons_of_mem _ hq)
    exact foot_off hOn (hnwOld q hq) h.1 h.2.1 h.2.2 hin hp
  have hoffE : OffTable tb1 [(elA, 200)] := by
    intro r hr
    rw [List.mem_singleton.1 hr]
    exact ⟨hbE (solid_table H P hs0 hOn), fun x hx q hq ↦ hbE (solid_tblk H P hs0 hOn hx hq)⟩
  have notFootE : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ InRange elA 200 p := by
    intro p hp he
    refine foot_off (b := (elA, 200)) hOn hnwE (fun r hr ↦ hbE (solid_seg H P hs0 hOn hr))
      (fun e he ↦ hbE (solid_empty H P hs0 hOn he)) hoffE he hp
  have notFr : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ FrOff c lOk p := fun p hp hw ↦ by
    rcases (fr_sound H lOk_ok hw).2.1 with h | h
    · refine (hOn.foot hp).2.1 ?_
      unfold scratchRet at h ⊢
      rwa [hrsp, ← H.rsp]
    · exact foot_not_frame hOn.held hF hp h
  -- The new element is the run's: it is live and off the frozen blocks.
  have hU := hpl.at_step H hs0 (fun _ h ↦ h) M.ranges hrm
  have hasE : Has ρ st.data.dmem elA 200 := fun i hi ↦
    (hpl.ok.live σ2 _ (hpl.hin.rt ▸ A.frame.2.1) A.frame.2.2.1 _ ⟨_, (A.live _ hblk2).1, helin _ (inRange_off0 hi)⟩).imp_right fun h ↦ h fun hf ↦ by
      have hin := (hU.hin.frozen σ1 m.dmem _ tb1 hOn.held.table (fun q hq ↦ by
        have hq : Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 q := .inr (.inl hq)
        exact keepD q (hOn.foot hq).1 (notFr q hq) (fun h ↦ notFootLa q hq (la16 h)) (notFootOld q hq) (hOn.foot hq).2.2) _ hf)
      exact notFootE _ (hin.elim (fun h ↦ .inr (.inl h)) fun ⟨y, hy, h⟩ ↦ .inl ⟨y, List.mem_append_right _ hy, h⟩) (inRange_off0 hi)
  refine hpl.walk_then p_eq hwf (env_in fun b hb ↦ by
    change b ∈ [(c.R - 8#64, 2808), (la, 24), (elA, 200)] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hpl.frame _ le_rfl
    · exact hpl.steps.has _
    · exact hasE) ⟨trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ .done _ ⟨hpc', ?_⟩, trivial⟩
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2808) := reg0 (X := cPush) rfl
  have hr1 : env.regions[1]? = some (la, 24) := rfl
  have hr2 : env.regions[2]? = some (elA, 200) := rfl
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hla16 : (la + 16#64).toNat = la.toNat + 16 := by
    have := P.noWrap; unfold NoWrap at this
    exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 16) (by omega)
  have hnw16 : NoWrap (la + 16#64) 8 := by
    have := P.noWrap; unfold NoWrap at this ⊢; rw [hla16]; omega
  have hsP : SameOutside st.data.dmem st'.data.dmem
      (fun p ↦ InRange (la + 16#64) 8 p ∨ InRange elA 200 p) :=
    (hm'.sameOutside_within hwf hwwP).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only at hb h1 h2
      · rw [hr1] at hb; cases hb
        left
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw16, hla16]
        omega
      · rw [hr2] at hb; cases hb
        right
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwE]
        omega
  have l16 : ∀ {p}, InRange (la + 16#64) 8 p → InRange la 24 p := fun hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw16, hla16] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff P.noWrap]
    omega
  have hfP : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ2 σ2
      (fun p ↦ InRange (la + 16#64) 8 p ∨ InRange elA 200 p) (fun _ ↦ False) st.data st'.data :=
    Frame.of_safe A.frame.2.1 A.frame.2.2.1 A.frame.2.2.2.2.2.1 hk' hsP (fun p hp ho ↦ by
      rcases hp with hp | hp
      · rcases A.frame.2.2.2.2.1 p ho with h | h | ⟨q, hq, hin⟩
        · exact (hsla.byte p (l16 hp)).1 h
        · exact not_isNone_of_isSome (hsla.byte p (l16 hp)).2 h
        · exact not_inRange_of_apart' hsla.nw (hnwOld q hq) (hsla.apart q hq) (l16 hp) hin
      · exact not_own_of_live A.frame.2.2.1 (A.live _ hblk2).1 (helin p hp) ho)
      fun l hl i hi hp ↦ by
        rcases hp with hp | hp
        · exact P.got l hl i hi (l16 hp)
        · exact A.frame.2.2.2.2.2.1.2.1 _ (A.live _ hblk2).1 l hl i hi (helin _ hp)
  have hfA := A.frame.trans hfP
  have keepAll : ∀ p, ¬ σ1.own p → ¬ FrOff c lOk p → ¬ InRange la 24 p →
      ¬ InRegions (hk.block lanesBytes) p → ¬ InRange elA 200 p → (m.dmem.get? p).isSome →
      st'.data.dmem.get? p = m.dmem.get? p := fun p h1 h2 h3 h4 h5 h6 ↦
    hfA.get_eq h1 (fun h ↦ by
      rcases h with (h | h) | (h | h)
      · exact h2 h
      · exact h3 (la16 h)
      · exact h3 (l16 h)
      · exact h5 h) (fun h ↦ h.elim h4 id) h6
  -- Frame words, from `m` to the rounds.
  have notXPF : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ InRange elA 200 p :=
    fun p hp he ↦ not_inRange_of_apart' hnwE hsF.nw (hbE hsF) he hp
  have frameKeep' : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ FrOff c lOk p →
      st'.data.dmem.get? p = m.dmem.get? p := fun p hp hn ↦
    keepAll p (hsF.byte p hp).1 hn (notLaF p hp) (notOldF p hp) (notXPF p hp) (hsF.byte p hp).2
  have frameWord' : ∀ {o n v : Nat}, o + n ≤ 2800 → 0 < n → avoids lOk o n = true →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun {o n v} hon hn hA hw ↦
    hw.of_agree fun i hi ↦ by
      have hin := inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi
      exact frameKeep' _ ((Arith.frame_range H.toHFrame hn hon).2.2 _ hin) (fr_avoid H hon hn hA hin)
  have pushWord : ∀ {o n v : Nat}, o + n ≤ 2800 → 0 < n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun {o n v} hon hn hw ↦
    hw.of_agree fun i hi ↦ by
      have hin := (Arith.frame_range H.toHFrame hn hon).2.2 _ (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
      exact hsP _ fun h ↦ h.elim (fun h ↦ notLaF _ hin (l16 h)) (notXPF _ hin)
  have hH : SegHeld σ2 st'.data.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 := by
    refine (hOn.held.agree (A.kept.trans hk') fun p hp ↦ keepAll p (hOn.foot hp).1 (notFr p hp)
      (notFootLa p hp) (notFootOld p hp) (notFootE p hp) (hOn.foot hp).2.2).of_rt'
      (fun y hy hy' ↦ (A.swap y).2 (.inl ⟨hy, fun hyo ↦ ?_⟩)) fun p hp ho ↦ ?_
    · have hpos := (blk_pos P.live y hyo).2
      have hin : InRange y.1 y.2 y.1 := by
        have := inRange_off0 (b := y.1) (n := y.2) hpos
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      have hfp : Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 y.1 := by
        rcases hy' with h | h | ⟨x, hx, h⟩
        · exact .inl ⟨y, mem_segRegions h, hin⟩
        · exact .inl ⟨y, by simp [segRegions, h], hin⟩
        · exact .inr (.inl (.inr ⟨x, hx, y, h, hin⟩))
      exact notFootOld _ hfp ⟨y, hyo, hin⟩
    · rcases hfA.2.2.2.2.1 p ho with h | h | h | h
      · exact h
      · exact absurd h (not_isNone_of_isSome (hOn.foot hp).2.2)
      · exact absurd h (notFootOld p hp)
      · exact h.elim
  -- The run from `m`, `keccak_steps`' old block given, the new one's element written.
  have hfL : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ (c.W p ∨ InRange la 24 p) ∨ InRegions (hk.block lanesBytes) p)
      (InRegions (hk.block lanesBytes)) m st'.data := by
    have h1 := hfA.mono
      (W' := fun p ↦ ((c.W p ∨ InRange la 24 p) ∨ InRegions (hk.block lanesBytes) p) ∨
        InRange elA 200 p)
      (G' := InRegions (hk.block lanesBytes)) (fun p hp ↦ by
        rcases hp with (h | h) | (h | h)
        · exact .inl (.inl (.inl (fr_sound H lOk_ok h).2.1))
        · exact .inl (.inl (.inr (la16 h)))
        · exact .inl (.inl (.inr (l16 h)))
        · exact .inr h) fun p h ↦ h.elim id False.elim
    refine ProverX64V3Clmul.KeccakGkr.Frame.absorb h1 fun p hp ↦ ?_
    rcases hfr with heq | hf
    · exact .inl (.inr (heq ▸ (⟨_, hblk2, helin p hp⟩ : InRegions (hk2.block lanesBytes) p)))
    · rcases hf _ hblk2 p (helin p hp) with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact .inr (.inl h)
  have hhdL : ∀ b ∈ hk2.block lanesBytes, b ∈ hk.block lanesBytes ∨
      Handed (c.S + 8) σ1 σ2 (InRegions (hk.block lanesBytes)) m st'.data b.1 b.2 := by
    intro b hb
    rcases A.handed with heq | hd
    · exact .inl (heq ▸ hb)
    · exact .inr (handed_later (hd b hb) (fun i hi ↦ hk' _ ((hd b hb).1 i hi)) fun p hp ↦ (handed_byte (hd b hb) hp).2.1)
  have hsRefl : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1
      (fun p ↦ c.W p ∨ InRange la 24 p) σ1 h1 s tb1 m m :=
    (segStep_of_frame (X := fun _ ↦ False) hOn hF
      (ProverX64V3Clmul.KeccakGkr.Frame.refl hOn.rt) (fun _ h ↦ h.elim) (HoleKept.refl _) (.refl _)).mono
      fun _ h ↦ h.elim
  have hoNotH1 : ∀ b ∈ hk.block lanesBytes, b ∉ h1.blocks := fun b hb hb1 ↦ by
    have := apart_self_pos (hap b hb b (List.mem_append_left _ hb1))
    have := (blk_pos P.live b hb).2
    omega
  -- The hole: since the reads' end (`AtPush.hole`), then the push's walk.
  have hhkP : HoleKept m st'.data :=
    A.hole.trans (ProverX64V3Clmul.Hints.holeKept_of_match hwf rfl hm')
  have opLocal := RowKit.opStep_of_push hla0 hOn.held.live hsRefl rfl hfL (A.kept.trans hk') hH rfl A.swap hhdL
    (fun b hb ↦ ⟨(hbl b hb).1, hoNotH1 b hb, (blk_pos P.live b hb).2⟩)
    (fun b _ ↦ by rw [tableNew_self]; exact List.not_mem_nil)
    (fun b hb r hr ↦ by
      rw [tableNew_self, List.append_nil] at hr
      exact b2 (solid_seg H P hs0 hOn (mem_segRegions hr)) b hb) hhkP
  have hrspE : rspOf st'.data = c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ hrspP]
    exact rsp_eval (X := cPush) rfl
  have hdfE : st'.data.df = false := hm'.df.trans A.df
  have hRo : ∀ p, RoByte p → ¬ InRegions (hk.block lanesBytes) p := fun p hr ⟨q, hq, hin⟩ ↦
    P.ro q (List.mem_cons_of_mem _ hq) p hin hr
  have hOn' := SegOn.of_opStep hOn opLocal (by rw [hrspE, hrsp]) hdfE (fun p hp ↦ by
      rcases hp with h | h
      · exact W_ro H.toHFrame h
      · exact P.ro _ List.mem_cons_self p h) hRo fun p ⟨q, hq, hin⟩ hs ↦ by
      have e : rspOf m - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
        rw [hrsp, BitVec.ofNat_add]; ring
      have hs' : InRange (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) p := by
        unfold scratchRet at hs; rw [e] at hs; exact hs
      exact not_inRange_of_apart' (hnwOld q hq) (solid_stack P hOn hrsp).nw
        (P.stack q (List.mem_cons_of_mem _ hq)) hin hs'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_opStep hOn hF hlk opLocal hRo fun p hp ↦ notOldF p hp
  -- The rows.
  have rowsNotOld : ∀ b ∈ rowBlocks c.rs, b ∉ hk.block lanesBytes := fun b hb hbo ↦ by
    have := apart_self_pos (P.rows b (List.mem_cons_of_mem _ hbo) b hb)
    have := rowBlocks_pos hb
    omega
  have rowsKeep : ∀ p, InRegions (rowBlocks c.rs) p →
      st'.data.dmem.get? p = m.dmem.get? p := fun p ⟨y, hy, hpy⟩ ↦
    keepAll p (not_own_of_live hla0 (hra.live y hy).1 hpy)
      (fr_apart H (by decide) (hra.live y hy).2.2 (hra.frame y hy) (hro.stack y hy) hpy)
      (fun hl ↦ not_inRange_of_apart' P.noWrap (hra.live y hy).2.2
        (P.rows _ List.mem_cons_self y hy) hl hpy)
      (fun ⟨q, hq, hin⟩ ↦ not_inRange_of_apart' (hnwOld q hq) (hra.live y hy).2.2
        (P.rows q (List.mem_cons_of_mem _ hq) y hy) hin hpy)
      (fun he ↦ not_inRange_of_apart' hnwE (hra.live y hy).2.2
        (hbE (solid_rows P hOn hra hy)) he hpy)
      (mapped_byte (hra.live y hy).2.1 hpy)
  have hrows' : RowsAt σ2 st'.data.dmem c.R s.seg c.rs :=
    hra.agree (fun p hp ↦ hp.elim
      (fun ha ↦ frameKeep' p (Arith.rowsArea_frame ha) fun h ↦ (fr_sound H lOk_ok h).2.2.1 ha)
      (rowsKeep p))
      fun b hb ↦ (A.swap b).2 (.inl ⟨(hra.live b hb).1, rowsNotOld b hb⟩)
  -- The step from the entry.
  have hrb : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, b ∈ c.σ.live ∧ b ∉ c.h.blocks ∧
      0 < b.2 := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(H.rows.live b hb).1,
        ErrCall.rows_not_mem ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩ b hb,
        rowBlocks_pos hb⟩
    · refine ⟨(P.live b hb).1, fun hbh ↦ ?_, (blk_pos P.live b hb).2⟩
      have := apart_self_pos (P.seg b (List.mem_cons_of_mem _ hb) b (mem_segRegions hbh))
      have := (blk_pos P.live b hb).2
      omega
  have hst : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ2 h1 s tb1
      (rowBlocks c.rs ++ hk2.block lanesBytes) c.m0 st'.data := by
    refine RowKit.opStep_of_push H.on.rt.2.2.1 H.on.held.live (hs0.mono fun p hp ↦ .inl hp)
      (by rw [hrsp, H.rsp])
      (hfL.mono (fun p hp ↦ hp.imp_right fun ⟨q, hq, hin⟩ ↦ ⟨q, List.mem_append_right _ hq, hin⟩)
        fun p ⟨q, hq, hin⟩ ↦ ⟨q, List.mem_append_right _ hq, hin⟩) (A.kept.trans hk') hH rfl (fun b ↦ ?_)
      (fun b hb ↦ ?_) hrb (fun b hb hbt ↦ ?_) (fun b hb r hr ↦ ?_) hhkP
    · rw [A.swap b]
      simp only [List.mem_append, not_or]
      by_cases hbr : b ∈ rowBlocks c.rs
      · have := (hra.live b hbr).1
        have := rowsNotOld b hbr
        tauto
      · tauto
    · rcases List.mem_append.1 hb with hb | hb
      · exact .inl (List.mem_append_left _ hb)
      · rcases hhdL b hb with h | hd
        · exact .inl (List.mem_append_right _ h)
        · exact .inr (Handed.mono_gift hd fun p ⟨q, hq, hin⟩ ↦
            ⟨q, List.mem_append_right _ hq, hin⟩)
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
      have hpos := (hrb b hb).2.2
      rcases List.mem_append.1 hb with hb | hb
      · have := apart_self_pos ((hro.table b hb).2 x hx b hbx); omega
      · have := apart_self_pos (hap b hb b (List.mem_append_right _ hbt)); omega
    · rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hr with hr | hr
        · exact hro.seg b hb r (mem_segRegions hr)
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          exact (hro.table b hb).2 x hx r hrx
      · rcases List.mem_append.1 hr with hr | hr
        · exact b2 (solid_seg H P hs0 hOn (mem_segRegions hr)) b hb
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          exact b2 (solid_tblk H P hs0 hOn hx hrx) b hb
  -- `keccak_steps`: its header's first 16 bytes kept, its length one more, the lanes stored.
  have keepLa : ∀ p, InRange la 16 p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hsP p fun h ↦ h.elim (fun h ↦ by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw16, hla16] at h
        rw [ProverX64V3Clmul.Runtime.inRange_iff (show NoWrap la 16 by have := P.noWrap; unfold NoWrap at this ⊢; omega)] at hp
        omega)
      fun he ↦ not_inRange_of_apart' hnwE P.noWrap (hbE hsla) he (la16 hp)
  have hcapW : WordAt st'.data.dmem la 8 hk2.cap.toNat :=
    A.hdr.1.of_agree fun i hi ↦ keepLa _ (inRange_off0 (by omega))
  have hptrW : WordAt st'.data.dmem (la + 8#64) 8 hk2.ptr.toNat :=
    A.hdr.2.1.of_agree fun i hi ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact keepLa _ (inRange_off0 (by omega))
  have hcapLt : ks.size + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt A.room hk2.cap.isLt
  have hlenW : WordAt st'.data.dmem (la + 16#64) 8 (ks.size + 1) := by
    have h := write_word hm' hr1 (o := 16) (by decide) (e := .bin .add .W64 (.reg .rbx) (.lit 1))
      fun t ht ↦ by
        have h := List.all_eq_true.mp hlenP t (List.mem_range.mpr ht)
        simpa only [decide_eq_true_eq] using h
    have hv : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env = BitVec.ofNat 64 (ks.size + 1) := by
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) _ = _
      rw [show st.data.regs.get64 .rbx = reg st.data .rbx from rfl, A.rbx]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
      rfl
    rwa [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt] at h
  have hdr' : VecHdrAt st'.data.dmem la hk2 (ks.push lanes).size := by
    rw [Array.size_push]
    exact ⟨hcapW, hptrW, hlenW, A.room⟩
  have hload : ∀ l (hl : l < 25), (Sym.load 0 (536 + 8 * l) 8).eval env =
      BitVec.ofNat 64 lanes[l].toNat := fun l hl ↦ by
    have hv := (A.lanesW l hl).1
    show env.load 0 (536 + 8 * l) 8 = _
    rw [show 536 + 8 * l = (528 + 8 * l) + 8 by omega]
    exact frame_load (X := cPush) rfl hv
  have hlanesE : ∀ l (hl : l < 25), WordAt st'.data.dmem
      (hk2.ptr + BitVec.ofNat 64 (lanesBytes * ks.size + 8 * l)) 8 lanes[l].toNat := by
    intro l hl
    have h := write_word hm' hr2 (o := 8 * l) (by omega) (e := .load 0 (536 + 8 * l) 8)
      fun t ht ↦ by
        have h := List.all_eq_true.mp (List.all_eq_true.mp helP l (List.mem_range.mpr hl)) t
          (List.mem_range.mpr ht)
        simpa only [decide_eq_true_eq] using h
    rw [hload l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _), helA,
      BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h
  have hksCap : ks.size ≤ hk.cap.toNat := P.hdr.2.2.2
  have holdL : ∀ i < lanesBytes * ks.size, st'.data.dmem.get? (hk2.ptr + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (hk.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have hiC : i < lanesBytes * hk2.cap.toNat := by rw [hL200] at hi hcapP ⊢; omega
    have hin2 : InRange hk2.ptr (lanesBytes * hk2.cap.toNat) (hk2.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 hiC
    rw [hsP _ fun h ↦ h.elim (fun h ↦ not_inRange_of_apart' hnwB hsla.nw (b2 hsla _ hblk2) hin2
        (l16 h)) fun he ↦ by
          rw [ProverX64V3Clmul.Runtime.inRange_iff hnwE, heE] at he
          rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB] at hin2
          have := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := hk2.ptr) (i := i)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiC _) hnwB)
          omega, A.old i hi]
    have hcap0 : hk.cap ≠ 0 := fun h0 ↦ by
      have h0' : hk.cap.toNat = 0 := by rw [h0]; rfl
      rw [h0'] at hksCap; rw [hL200] at hi; omega
    have hiO : i < lanesBytes * hk.cap.toNat := by rw [hL200] at hi ⊢; omega
    have hmem : (hk.ptr, lanesBytes * hk.cap.toNat) ∈ hk.block lanesBytes := by
      unfold VecHdr.block
      split
      · exact absurd ‹_› hcap0
      · exact List.mem_singleton_self _
    have hinO : InRange hk.ptr (lanesBytes * hk.cap.toNat) (hk.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 hiO
    exact M.lanes _ (.inr ⟨_, hmem, hinO⟩)
  have hLS : LanesStep c.m0.dmem st'.data.dmem la hk hk2 ks (ks.push lanes) :=
    .inr ⟨lanes, rfl, hdr', A.cap63, hlanesE, holdL⟩
  have hbl2 : BlocksLive σ2 st'.data.dmem (hk2.block lanesBytes) := fun b hb ↦
    ⟨(A.live b hb).1, fun i hi ↦ hk' _ ((A.live b hb).2.1 i hi), (A.live b hb).2.2⟩
  have hNO : NotOwned σ2 [(la, 24)] := fun p ⟨r, hr, hin⟩ ho ↦ by
    rw [List.mem_singleton.1 hr] at hin
    rcases A.frame.2.2.2.2.1 p ho with h | h | ⟨q, hq, hq'⟩
    · exact (hsla.byte p hin).1 h
    · exact not_isNone_of_isSome (hsla.byte p hin).2 h
    · exact not_inRange_of_apart' hsla.nw (hnwOld q hq) (hsla.apart q hq) hin hq'
  refine ⟨⟨⟨hrspE, hdfE, fun p hp hn ↦ ?_, ?_⟩,
    ⟨σ2, h1, tb1, hk2, hst, hrows', hOn', hF', hlk', hro, hLS, hbl2,
      fun b hb r hr ↦ b2 (solid_rows P hOn hra hr) b hb, fun b hb ↦ ?_, fun b hb ↦ ?_, hNO⟩,
    M.entry, M.own, M.ranges, H.toHFrame.ownPaged, M.rowsEq, M.align, ?_,
    fun p hp ↦ (rowsKeep p hp).trans (M.toMid.rowsKept H p hp)⟩,
    fun l hl ↦ pushWord (by omega) (by decide) (A.lanesW l hl).2,
    frameWord' (by decide) (by decide) (by decide) M.fpW,
    ⟨frameWord' (by decide) (by decide) (by decide) M.flagsW.w1312,
      frameWord' (by decide) (by decide) (by decide) M.flagsW.w1076,
      frameWord' (by decide) (by decide) (by decide) M.flagsW.w1080,
      frameWord' (by decide) (by decide) (by decide) M.flagsW.w1320,
      frameWord' (by decide) (by decide) (by decide) M.flagsW.outW⟩,
    M.fit, M.nbump, M.cntsLen, M.cnts.keep fun o v h1 h2 hw ↦
      frameWord' (by omega) (by decide) (by
        simp only [avoids, lOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq]
        omega) hw,
    pushWord (by decide) (by decide) A.fillW⟩
  · rw [frameKeep' p hp (fr_fw H lOk_ok hp hn)]
    exact M.keep p hp hn
  · exact (hm'.regs .r15 _ hr15P).trans (A.r15.trans M.r15)
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨P.frame _ List.mem_cons_self, P.stack _ List.mem_cons_self, hlo.1, hlo.2.1⟩
    · exact ⟨b2 hsF b hb, b2 (solid_stack P hOn hrsp) b hb,
        fun r hr ↦ b2 (solid_seg H P hs0 hOn hr) b hb, fun e he ↦ b2 (solid_empty H P hs0 hOn he) b hb⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact hlo.2.2 _ List.mem_cons_self
    · exact ⟨b2 (solid_table H P hs0 hOn) b hb, fun x hx q hq ↦ b2 (solid_tblk H P hs0 hOn hx hq) b hb⟩
  · have h := frameWord' (o := 0) (n := 8) (by decide) (by decide) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
