module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Tails
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowPut
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TailA3Walks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.TailA2Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `Cell`'s puts

`put(a3, c2.word)` (from 7133) and `put(a2, c3.word)` (from 7153), each a `PutKit` copy
(`Write.TailCuts`) re-based at its entry: its context the handler's at the tail's machine `m`
(`Mid`'s step's witnesses), the cell, the full word at `vo`, the copy's ghosts `a3` (`56`) and
`a2`'s 8 bytes (`63`).

- `tail_start`: the entry's machine is at the copy's first cut (`PutKit.at_start`);
- `tail_run`: from the entry, `put` done at the bumps' entry (8317) with `BumpsPre`, or a stop
  entry; generic in the copy (its walks' facts given);
- `putA3_spec`, `putA2_spec`: `PutA3Spec`, `PutA2Spec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PN PX AtP LPre gE ExOk LowG Low33
  base_rs ens_leaf usedT_eval Lanes)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A tail's put piece**: the handler's context at the tail's machine `m` (its runtime `σ'`,
tables `h'`, `TABLE` `tb'`), the cell `t`, the word `v`, the copy's ghosts. -/
def tailX (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (tb' : Option GPowHdr) (s : SegMem GPow)
    (m : MachineData) (t : Nat) (v : E) (a3 v32 : Nat) : PCtx :=
  ⟨c.toHCtx.at σ' h' s tb' m, t, v, putEx a3 v32⟩

end

public section

/-- The exit's cut, the same for both copies. -/
theorem tailExit_eq (P : TailIx) (regs : List (Reg64 × Sym)) :
    (tailCuts P regs).exit = mkTail 8317 PutKit.rs keptR putWords := rfl

theorem tailExit_facts : (mkTail 8317 PutKit.rs keptR putWords).S.reg .rsp = some (.ptr 0 8) ∧
    (mkTail 8317 PutKit.rs keptR putWords).S.reg .r15 = some (.var 15) ∧
    (mkTail 8317 PutKit.rs keptR putWords).S.reg .r12 = some r12S ∧
    (mkTail 8317 PutKit.rs keptR putWords).S.reg .r14 = some r14S ∧
    (⟨0, 40, 8, .var 63⟩ : Write) ∈ (mkTail 8317 PutKit.rs keptR putWords).words ∧
    (⟨0, 32, 8, .var 56⟩ : Write) ∈ (mkTail 8317 PutKit.rs keptR putWords).words ∧
    (⟨0, 56, 8, .var 56⟩ : Write) ∈ (mkTail 8317 PutKit.rs keptR putWords).words ∧
    (mkTail 8317 PutKit.rs keptR putWords).dirty.all DirtyOk = true := by decide +kernel

/-- `ensure`'s `used` from the cell's 8 bytes `cg`: as from the cell. -/
theorem usedT_eqL [Kraken.Labels] {env : Env} {cg : Nat} (hl : Low33 env cg) :
    (PutKit.usedT (.var cg)).eval env = (PutKit.usedT (.var 33)).eval env := by
  simp only [PutKit.usedT, PutKit.usedS, SBool.eval, Sym.eval, UnOp.apply, hl]
  rfl

/-- The word's lanes at `R + vo` as the frame words `valAt vo` (from `R - 8`). -/
theorem val_addr (R : BitVec 64) (vo : Nat) :
    R - 8#64 + BitVec.ofNat 64 (vo + 8) = R + BitVec.ofNat 64 vo ∧
      R - 8#64 + BitVec.ofNat 64 (vo + 16) = R + BitVec.ofNat 64 vo + 8#64 ∧
      R - 8#64 + BitVec.ofNat 64 (vo + 24) = R + BitVec.ofNat 64 vo + 16#64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.ofNat_add]; ring
  · rw [show vo + 16 = vo + 8 + 8 by omega, BitVec.ofNat_add, BitVec.ofNat_add]; ring
  · rw [show vo + 24 = vo + 8 + 16 by omega, BitVec.ofNat_add, BitVec.ofNat_add]; ring

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}

omit [Host] in
theorem tailX_exOk {c : OpCtx} {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    {s : SegMem GPow} {m : MachineData} {t : Nat} {v : E} {a3 v32 : Nat} :
    ExOk (tailX c σ' h' tb' s m t v a3 v32) := fun p hp ↦ by
  change p ∈ putEx a3 v32 at hp
  change 50 ≤ p.1 ∧ (putEx a3 v32).lookup p.1 = some p.2
  simp only [putEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by simp, rfl⟩

/-- **A tail's put**: from its entry (the cut `tailStart P regs`), `put(t, v)` done at the bumps'
entry (8317) with `BumpsPre`, or a stop entry; the copy's walks' facts given. -/
theorem tail_run (hR : ρ.Ok) (hF : ρ.Full) (hp : Placed code k) (hI : HIn ρ c.toHCtx) (hop : OpPre c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) {a2 a3 v32 : Nat} {s : SegMem GPow} {v : E}
    {m : MachineData} (T : TailPre c a2 a3 v32 s m) (hroom : Room ρ s 1 1) {P : TailIx} {regs : List (Reg64 × Sym)}
    {t : Nat}
    (hcg : (P.cg = 56 ∧ t = a3 ∧ regs = [(.r9, .un .trunc .W32 (.var 56))]) ∨
      (P.cg = 63 ∧ t = a2 ∧ regs = []))
    (hv : WordE m.dmem (c.R + BitVec.ofNat 64 P.vo) v) {jt : List (Nat × Nat)} {cs : List Nat}
    {S0 : SState}
    (hw : run code jt cs (tailStart P regs).i (tailStart P regs).S =
      some [{ conds := [], S := S0, stop := .at (tailCuts P regs).ens.i }])
    (hok : edgeOk2 (σET S0) (tailStart P regs) (tailCuts P regs).ens 2 S0 limET = true)
    (hcov : ((tailStart P regs).dirty ++ limET).all
      (covered (σET S0) [] (tailStart P regs) (tailCuts P regs).ens) = true)
    (hvals : σET S0 = [(47, PutKit.usedT (.var P.cg))]) (hC : (tailCuts P regs).Ok [])
    (W : PutKit.WalksW (tailCuts P regs) jt P.cg (.reg .rdx) (.reg .rcx) (.reg .rax)
      Lanes.full) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧ BumpsPre c a2 a3 (s.put t v) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + P.start)⟩ := by
  have M : Deref.Mid c s m := T.toMid
  obtain ⟨σ', h', tb', hst', hra', hOn', hF', hlk', hro'⟩ := M.step
  let X := tailX c σ' h' tb' s m t v a3 v32
  have HX : HFrame X.d := ⟨M.rsp, hOn', M.align, hF', hlk', ownPaged_of_own M.ownPaged M.own⟩
  have ha2 : a2 < 2 ^ 28 := by have := T.a2Lt; unfold maxCells at this; exact this
  have ha3 : a3 < 2 ^ 28 := by have := T.a3Lt; unfold maxCells at this; exact this
  have hv32 : v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt T.a2W8; simpa using this
  have hlow : v32 % 2 ^ 32 = a2 := T.v32a
  have ht : t < 2 ^ 28 := by rcases hcg with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
  have HL : LPre X frT [] :=
    { toHFrame := HX, ex := tailX_exOk, tlt := ht, frIn := PutKit.frIn_of HX (by decide),
      osOk := by decide }
  have g56 : ∀ {g : Nat → BitVec 64}, Gh X g → g 56 = BitVec.ofNat 64 a3 := fun hg ↦
    hg.ex (56, BitVec.ofNat 64 a3) (by show _ ∈ putEx a3 v32; simp [putEx])
  have g63 : ∀ {g : Nat → BitVec 64}, Gh X g → g 63 = BitVec.ofNat 64 v32 := fun hg ↦
    hg.ex (63, BitVec.ofNat 64 v32) (by show _ ∈ putEx a3 v32; simp [putEx])
  have hLow : LowG X P.cg := fun g hg ↦ by
    show (g P.cg).setWidth 32 = BitVec.ofNat 32 t
    apply BitVec.eq_of_toNat_eq
    rcases hcg with ⟨hc, htv, -⟩ | ⟨hc, htv, -⟩ <;> rw [hc]
    · rw [g56 hg]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [g63 hg]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  -- The entry's machine at the copy's first cut.
  have hg0 : Gh X (gE X) := PutKit.gE_gh HX tailX_exOk
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := tailStart P regs) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg0.base] at b0
  rw [hg0.sa] at b1
  have hS := HX.on.held.full
  have key : ∀ {a : BitVec 64} {n x : Nat} {w : Sym}, WordAt X.d.m0.dmem a n x →
      (w.eval ((tailStart P regs).envAt k (gE X) X.d.m0)).toNat = x →
      WordAt X.d.m0.dmem a n (w.eval ((tailStart P regs).envAt k (gE X) X.d.m0)).toNat :=
    fun h e ↦ by rw [e]; exact h
  obtain ⟨va0, va1, va2⟩ := val_addr c.R P.vo
  have hA0 : At2 k X.d.m0 8 (Out X.d) NoH (tailStart P regs) (PF X frT X.d.s fun _ ↦ True)
      (gE X) ⟨X.d.m0, Host.addrOf (k + (tailStart P regs).i)⟩ := by
    refine PutKit.at_start HX tailX_exOk rfl rfl rfl rfl rfl M.df (os := []) rfl (by decide)
      (fun p hp ↦ ?_) (fun w hw ↦ ?_)
    · have hp' : p = (.rsp, .ptr 0 8) ∨ p = (.r12, r12S) ∨ p = (.rdi, .ptr 1 0) ∨ p ∈ regs ∨
          p = (.r15, .var 15) := by
        simpa only [tailStart, mkTail, mkPut, r12K, List.cons_append, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false, List.nil_append] using hp
      rcases hp' with rfl | rfl | rfl | hp | rfl
      · show rspOf X.d.m0 = ((tailStart P regs).envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
        rw [b0, HX.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · apply BitVec.eq_of_toNat_eq
        show (reg m .r12).toNat = (UnOp.apply .trunc .W32 (gE X 63)).toNat
        rw [T.r12, g63 hg0]
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · show X.d.m0.regs.get64 .rdi =
          ((tailStart P regs).envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact T.rdi
      · rcases hcg with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · rw [List.mem_singleton] at hp
          subst hp
          apply BitVec.eq_of_toNat_eq
          show (reg m .r9).toNat = (UnOp.apply .trunc .W32 (gE X 56)).toNat
          rw [T.r9, g56 hg0]
          simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        · cases hp
      · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
    · simp only [tailStart, mkTail, mkPut, putWords, PutKit.valAt, putSeg, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> dsimp only
      · rw [b0]
        refine key (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_
        show (((tailStart P regs).envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact key (FrameAddress.frameW T.a2W8) (by
          show (gE X 63).toNat = _; rw [g63 hg0]; exact toNat_ofNat_of_wordAt T.a2W8 le_rfl)
      · rw [b0]
        exact key (FrameAddress.frameW T.a3W) (by
          show (gE X 56).toNat = _; rw [g56 hg0]; exact toNat_ofNat_of_wordAt T.a3W le_rfl)
      · rw [b0]
        exact key (FrameAddress.frameW T.a3W48) (by
          show (gE X 56).toNat = _; rw [g56 hg0]; exact toNat_ofNat_of_wordAt T.a3W48 le_rfl)
      · rw [b0, show X.d.R = c.R from rfl, va0]
        exact key hv.1 (by show (gE X 30).toNat = _; rw [hg0.v0]; rfl)
      · rw [b0, show X.d.R = c.R from rfl, va1]
        exact key hv.2.1 (by show (gE X 31).toNat = _; rw [hg0.v1]; rfl)
      · rw [b0, show X.d.R = c.R from rfl, va2]
        exact key hv.2.2 (by show (gE X 32).toNat = _; rw [hg0.v2]; rfl)
      · rw [b1]
        exact key hS.seg.used (by
          show (gE X 44).toNat = _; rw [hg0.used]
          exact toNat_ofNat_of_wordAt hS.seg.used le_rfl)
      · rw [b1]
        exact key hS.seg.own.1 (by
          show (gE X 40).toNat = _; rw [hg0.own0]
          exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide))
      · rw [b1]
        exact key hS.seg.own.2.1 (by
          show (gE X 41).toNat = _; rw [hg0.own1]
          exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide))
      · rw [b1]
        exact key hS.seg.own.2.2.1 (by
          show (gE X 42).toNat = _; rw [hg0.own2]
          exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide))
      · rw [b1]
        exact key hS.seg.own.2.2.2 (by
          show (gE X 43).toNat = _; rw [hg0.own3]
          exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide))
      · rw [b1]
        exact key hS.pages.1 (by show (gE X 45).toNat = _; rw [hg0.pgt])
      · rw [b1]
        exact key hS.pages.2 (by
          show (gE X 46).toNat = _; rw [hg0.n]
          exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl)
  -- `ensure(t)`, to `ens`.
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt HX.on.held.full.seg.used
  have hIX : HIn ρ X.d := M.hin hop hI hst' hroom
  have hEns : Eventually ρ.tr (AtP k X (tailCuts P regs).ens (PN X frT))
      ⟨X.d.m0, Host.addrOf (k + (tailStart P regs).i)⟩ := by
    refine At2.walkE hR hp hA0 (PutKit.cut_rs hR hIX rfl hg0.base hg0.sa _) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    have e : ∀ i, gOf (σET S0) ((tailStart P regs).envAt k (gE X) X.d.m0) i =
        (sv [(47, PutKit.usedT (.var P.cg))] i).eval
          ((tailStart P regs).envAt k (gE X) X.d.m0) := fun i ↦ by rw [gOf, hvals]
    have hlo : Low33 ((tailStart P regs).envAt k (gE X) X.d.m0) P.cg :=
      hLow.low33 HL (env := (tailStart P regs).envAt k (gE X) X.d.m0) hg0
    have h47 : gOf (σET S0) ((tailStart P regs).envAt k (gE X) X.d.m0) 47 =
        BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
      rw [e]
      exact (usedT_eqL hlo).trans (usedT_eval hg0.t hg0.used (by have : X.t < 2 ^ 28 := ht; omega) hu)
    have hg' : Gh X (gOf (σET S0) ((tailStart P regs).envAt k (gE X) X.d.m0)) := by
      refine hg0.of_eq (fun i hi ↦ ?_) tailX_exOk
      rw [e]
      have h47' : i ≠ 47 := by
        rcases (show i ∈ PutKit.keptGh ∨ 50 ≤ i from hi) with hi | hi
        · intro h; subst h; simp [PutKit.keptGh] at hi
        · omega
      simp only [sv, List.lookup, beq_eq_false_iff_ne.2 h47', Option.getD_none]
      rfl
    exact .done _ (ens_leaf HL (A := tailStart P regs) (B := (tailCuts P regs).ens)
      (limF := [(0, 72, 80), (0, 104, 112)]) rfl rfl ⟨rfl, rfl, rfl⟩ rfl
      (by simp [tailCuts, mkTail, mkPut]) hA0 id hok hcov (by decide) hg' h47 hm hpc)
  refine (hEns.bindR fun _ hE ↦ PutKit.run_ensW hR hF hIX hp hO hG hSp HL hLow hC Lanes.full_ok W hE).bindR
    fun st' h ↦ ?_
  rcases h with ⟨g', hE⟩ | h
  · rw [tailExit_eq] at hE
    obtain ⟨hg', hdf', σ3, h3, tb3, hs3, -⟩ := hE.p
    obtain ⟨xr, x15, x12, x14, xw32, xw24, xw48, xd⟩ := tailExit_facts
    have hErs : (mkTail 8317 PutKit.rs keptR putWords).rs = PutKit.rs ++ [] := rfl
    have K2 := keeps_put s t v
    have hrsp' : rspOf st'.data = c.R := PutKit.cut_rsp hErs xr hE hg'
    have hr15' : reg st'.data .r15 = reg m .r15 := by
      show st'.data.regs.get64 .r15 = _
      rw [hE.m.regs .r15 _ x15]
      exact hE.fixed.regs .r15
    have M2 : Deref.Mid c (s.put t v) st'.data :=
      M.of_step hst' hra' hOn' hF' hlk' hro' hs3
        (fun p hp ↦ wp_mid HX rfl rfl M.entry.1 (by decide) hp)
        (fun p hp ↦ PutKit.WP_ro HX HL.frIn hp) K2.own (SegMem.put_ranges _ _ _) (M.cache.core (SegMem.put_core _ _ _)) K2.rows (K2.nbump.trans M.nbump)
        (fun k' ↦ by rw [K2.counts k']; exact M.fit k') hrsp' hdf' hr15'
        (keep_at HX rfl hErs hE hg' xd)
    have h63 := g63 hg'
    have hw32 := frame_wordP (X := X) (o := 32) hErs hE hg' xw32 (by
      show (g' 63).toNat = _; rw [h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]) (by
      simpa using hv32)
    have e12 : (reg st'.data .r12).toNat = a2 := by
      show (st'.data.regs.get64 .r12).toNat = _
      rw [hE.m.regs .r12 _ x12]
      show (UnOp.apply .trunc .W32 (g' 63)).toNat = _
      rw [h63]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have e14 : (reg st'.data .r14).toNat = a2 + 1 := by
      show (st'.data.regs.get64 .r14).toNat = _
      rw [hE.m.regs .r14 _ x14]
      show (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (g' 63)) (BitVec.ofNat 64 1)).toNat = _
      rw [h63]
      simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth,
        BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine .done _ (.inl ⟨hE.pc, {
      toMid := M2
      a2Lt := T.a2Lt
      a3Lt := T.a3Lt
      a2W := by have := wordAt4 hw32; rwa [hlow] at this
      a3W := frame_wordP (X := X) (o := 24) hErs hE hg' xw24 (x := a3) (by
        show (g' 56).toNat = _; rw [g56 hg', BitVec.toNat_ofNat]; omega) (by omega)
      a3W48 := frame_wordP (X := X) (o := 48) hErs hE hg' xw48 (x := a3) (by
        show (g' 56).toNat = _; rw [g56 hg', BitVec.toNat_ofNat]; omega) (by omega)
      r12 := e12
      r14 := e14 }⟩)
  · exact .done _ (.inr h)

/-- **`put(a3, c2.word)`'s tail** (7133). -/
theorem putA3_spec (hR : ρ.Ok) (hF : ρ.Full) (hp : Placed code k) (hI : HIn ρ c.toHCtx) (hop : OpPre c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) : PutA3Spec ρ k c :=
  fun _ _ _ _ _ _ T hroom hv ↦ tail_run hR hF hp hI hop hO hG hSp T hroom (P := a3Ix) (.inl ⟨rfl, rfl, rfl⟩) hv TA3.wS
    TA3.ok_SE.1 TA3.ok_SE.2 TA3.ok_E_vals TA3.cuts_ok TA3.walks

/-- **`put(a2, c3.word)`'s tail** (7153). -/
theorem putA2_spec (hR : ρ.Ok) (hF : ρ.Full) (hp : Placed code k) (hI : HIn ρ c.toHCtx) (hop : OpPre c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) : PutA2Spec ρ k c :=
  fun _ _ _ _ _ _ T hroom hv ↦ tail_run hR hF hp hI hop hO hG hSp T hroom (P := a2Ix) (.inr ⟨rfl, rfl, rfl⟩) hv TA2.wS
    TA2.ok_SE.1 TA2.ok_SE.2 TA2.ok_E_vals TA2.cuts_ok TA2.walks

end

#guard_axioms putA3_spec
#guard_axioms putA2_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
