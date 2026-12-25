module

public import ProverX64V3Clmul.Ntt.Gathered.Groups
public import ProverX64V3Clmul.Ntt.Gathered.StreamLoop
public import ProverX64V3Clmul.Ntt.Gathered.GatherLoop

/-!
# `GatheredPass::run`'s task closure: a copy of a loop between two cuts

`Ok.strSeg`, `Ok.plSeg`, `Ok.gaSeg`: any copy of a streamed drain (`StreamSite`), of a plain drain (`PieceSite`) or of a
gather (`GatherSite`), from a cut at its first row's head to a cut at its exit, for a group `Geo` and a buffer in the
lines (`Bf`), given the registers (`SRegs`, `PRegs`, `GRegs`) and the frame's words the copy reads. The continuation
`cont` proves the exit cut's registers and facts from the claim after the loop.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

namespace GCtx

variable (x : GCtx)

/-- **A streamed drain's registers** at its first row: rows of `K` lines from word `base` of the window, from the buffer
`a`. -/
structure SRegs (L : StreamSite) (K base : Nat) (a : BitVec 64) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  rax : reg d .rax = w64 (2 ^ x.gp.g * K)
  rcx : reg d .rcx = w64 K
  rdx : reg d .rdx = x.w + w64 (8 * base)
  rsi : reg d .rsi = w64 (64 * K)
  c : reg d L.c = 0#64
  e : reg d L.e = a
  st : ∀ r, L.st = some r → reg d r = w64 (x.gp.step * x.gp.numNtts)
  r15 : L.reload = false → reg d .r15 = x.pass

/-- **A plain drain's registers** at its first row: rows of `K` pieces of `pw` words, `ps` words apart in the window. -/
structure PRegs (L : PieceSite) (K pw ps base : Nat) (a : BitVec 64) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  pc : reg d L.pc = w64 pw
  by_ : reg d L.by_ = w64 (8 * pw)
  st : reg d L.st = w64 (8 * ps)
  rem : reg d L.rem = w64 (2 ^ x.gp.g * (K * pw))
  dstH : reg d L.dstH = x.w + w64 (8 * base)
  srcH : reg d L.srcH = a

/-- **A gather's registers** at its first row. -/
structure GRegs [Kraken.Labels] (L : GatherSite) (pw base : Nat) (a : BitVec 64) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  st : ∀ r, L.st = .inl r → reg d r = w64 (8 * (x.gp.step * x.gp.numNtts))
  ind : L.ind = true → reg d .r12 = (Kraken.Labels.label! "memcpy").toBitVec
  pc : L.oPc = none → reg d L.pc = w64 pw
  rem : reg d L.rem = w64 (2 ^ x.gp.g * pw)
  dst : reg d L.dst = a
  src : reg d L.src = x.w + w64 (8 * base)

end GCtx

end

public section

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok) {code : List Directive} {k : Nat} (hp : Placed code k)
  {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
  {row lane : Nat → Nat} {K pc ps base : Nat} {a : BitVec 64}
include hx hp hA hAr hg hrun

omit hAr in
/-- **A streamed drain** between two cuts. -/
theorem Ok.strSeg {L : StreamSite} (C : L.Code code) (hs : segOk A B [] = true) (hiA : A.i = L.head)
    (hiB : B.i = L.exit) (hstr : x.stream = true) (geo : Geo x.gp row lane K 8 ps base)
    (h8 : ∀ q, lane (q * 8) % 8 = 0) (hb : Bf l st.data.dmem a (2 ^ x.gp.g * K * 8))
    (hLG : ∀ t < 2 ^ x.gp.g * K * 8, BytesAt st.data.dmem (Commit.off a (8 * t)) (x.LG (row t) (lane t)).toBytes)
    (hD : ∀ i < x.gp.held, ∀ j < x.n, D' (x.gp.firstRow + i) j ↔ D (x.gp.firstRow + i) j ∨
      ∃ t < 2 ^ x.gp.g * K * 8, row t = x.gp.firstRow + i ∧ lane t = j)
    (hps : (184, ps) ∈ gpassWords x.gp x.src x.stream) (hr : x.SRegs L K base a st.data) {fv : BitVec 64}
    (hfw : Wd st.data.dmem (x.F + BitVec.ofNat 64 L.fo) fv) (hfo : L.fo < 500)
    (hst : L.st = none → fv = BitVec.ofNat 64 (x.gp.step * x.gp.numNtts)) (hre : L.reload = true → fv = x.pass)
    (cont : ∀ st' : MachineState, x.RunG D' l len f st'.data →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      reg st'.data .rsp = x.F → reg st'.data .r15 = x.pass → (∀ r ∈ L.keep, reg st'.data r = reg st.data r) →
      (∀ p ∈ B.regs, reg st'.data p.1 = p.2.eval (B.envAt k g st'.data)) ∧ P' g st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) st := by
  have hR := geo.runs
  have hlt := hx.bf_lt hrun.rtIn hb
  have hnn := nil_slots
  have hpw := hx.passWord hrun hps
  have hwin : ∀ q < 2 ^ x.gp.g * K, ∀ i < 64,
      InRange x.w (8 * x.len) (winPiece x.gp row lane x.w 8 q + BitVec.ofNat 64 i) := fun q hq i hi ↦
    win_piece geo.pl hR hq (inRange_add' hi)
  let y : SArgs := ⟨x.F, x.pass, x.w + BitVec.ofNat 64 (8 * base), a, x.gp.step * x.gp.numNtts, ps, K, 2 ^ x.gp.g, fv,
    st.data.dmem, winPiece x.gp row lane x.w 8, bufPiece a 8, fun r ↦ reg st.data r⟩
  have hS : SOk L y := by
    refine ⟨geo.kPos, by show 64 * (2 ^ x.gp.g * K) < 2 ^ 64; omega,
      pieces_drain geo.pl hR hx.win_nw (hx.bf_win hrun.rtIn hb) (fun _ _ h ↦ h) (fun _ _ h ↦ h),
      fun i _ j hj ↦ geo.dst hj, fun q _ ↦ ?_, fun q hq i hi ↦ hrun.kept _ (hx.win_map (hwin q hq i hi)),
      fun q hq i hi ↦ (hx.line_rt hrun.rtIn (hb.piece hq (inRange_add' hi))).2.1,
      fun q hq ↦ hx.winPiece_nw geo.pl hR (by decide) hq, fun q hq ↦ hb.piece_nw (by decide) hq, fun q hq ↦ ?_,
      ⟨?_, hpw, fun q hq i hi h ↦ ?_⟩, ⟨?_, hfw, fun q hq i hi h ↦ ?_⟩, hst, hre⟩
    · show a + BitVec.ofNat 64 (8 * (q * 8)) = a + BitVec.ofNat 64 (64 * q)
      rw [show 8 * (q * 8) = 64 * q by omega]
    · have hal : 64 ∣ x.w.toNat := hx.al hstr
      have hn8 : 8 ∣ (row (q * 8) - x.gp.firstRow) * x.gp.numNtts := Dvd.dvd.mul_left (hx.geo.lines hstr) _
      have hl8 := h8 q
      show (x.w + BitVec.ofNat 64 (8 * ((row (q * 8) - x.gp.firstRow) * x.gp.numNtts + lane (q * 8)))).toNat % 32 = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have : x.pass.toNat + 193 ≤ 2 ^ 64 := hx.rsI_nw (r := (x.pass, 193)) (by
        unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
        simp)
      show (x.pass + BitVec.ofNat 64 184).toNat + 8 ≤ 2 ^ 64
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · obtain ⟨e, ht⟩ := inRange_base h
      have h' := hwin q hq _ ht
      rw [e, NativeRustcX64.Sym.addr_add] at h'
      exact hx.win_out h' (rsL_own (r := 4) rfl (184 + i) (by omega))
    · have := (hx.F_add (i := L.fo) (by omega)).2; have := hx.rsp_lt; have := hx.S_le; have := hx.sc
      show (x.F + BitVec.ofNat 64 L.fo).toNat + 8 ≤ 2 ^ 64
      omega
    · obtain ⟨e, ht⟩ := inRange_base h
      have h' := hwin q hq _ ht
      rw [e, NativeRustcX64.Sym.addr_add, (hx.F_add (i := L.fo + i) (by omega)).1] at h'
      exact hx.win_stack h' (hx.frameByte (by omega)).2
  have h0 : Row L y 0 st.data := by
    refine ⟨⟨Nat.two_pow_pos _, hr.rsp, hr.rax, hr.rcx, hr.rdx, hr.rsi, hr.c, fun _ _ ↦ rfl, hrun.df, ?_⟩, ?_, hr.st,
      hr.r15⟩
    · rw [Nat.zero_mul]; exact Copied.zero
    · refine hr.e.trans ?_
      show a = a + BitVec.ofNat 64 (64 * (0 * K))
      rw [Nat.zero_mul, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (stream_loop hp C hS h0 (hiA ▸ hA.pc)).bind fun st' ⟨hpc', hF⟩ ↦ .done _ ?_
  have hC : Copied st.data.dmem (winPiece x.gp row lane x.w 8) (bufPiece a 8) (8 * 8) (StkB x.F x.Sc [])
      (2 ^ x.gp.g * K) st'.data.dmem := hF.mem.mono fun _ h ↦ h.elim
  have hrun' := hx.drained hrun geo.pl hR hLG hD hnn hC hF.df
  obtain ⟨hreg, hP⟩ := cont st' hrun' (fun p hp ↦ hx.line_kept hrun.rtIn geo.pl hR hnn hC hp) hF.rsp hF.r15 hF.keep
  exact ⟨g, hx.arrive hA hg hrun hs (hiB ▸ hpc') hC.kept hC.same (fun p h ↦ h.elim
    (fun ⟨q, hq, h⟩ ↦ .inr (.inr (win_piece geo.pl hR hq h))) .inl) hrun' hreg hP⟩

/-- **A plain drain** between two cuts. -/
theorem Ok.plSeg {L : PieceSite} (C : L.Code code) (hcpy : MemcpySpec x.Sc) (hs : segOk A B L.slots = true)
    (hgw : ⟨2, 0, 8, .label "memcpy"⟩ ∈ A.words) (hiA : A.i = L.head)
    (hiB : B.i = L.exit) (geo : Geo x.gp row lane K pc ps base) (hb : Bf l st.data.dmem a (2 ^ x.gp.g * K * pc))
    (hLG : ∀ t < 2 ^ x.gp.g * K * pc, BytesAt st.data.dmem (Commit.off a (8 * t)) (x.LG (row t) (lane t)).toBytes)
    (hD : ∀ i < x.gp.held, ∀ j < x.n, D' (x.gp.firstRow + i) j ↔ D (x.gp.firstRow + i) j ∨
      ∃ t < 2 ^ x.gp.g * K * pc, row t = x.gp.firstRow + i ∧ lane t = j)
    (hr : x.PRegs L K pc ps base a st.data) {rw : Nat → BitVec 64}
    (hrd : ∀ o ∈ L.reads, Wd st.data.dmem (x.F + BitVec.ofNat 64 o) (rw o))
    (eW : rw L.oW = BitVec.ofNat 64 (K * pc)) (eRW : rw L.oRW = BitVec.ofNat 64 (K * pc))
    (eRB : rw L.oRB = BitVec.ofNat 64 (8 * (K * pc)))
    (eST : rw L.oST = BitVec.ofNat 64 (8 * (x.gp.step * x.gp.numNtts)))
    (cont : ∀ st' : MachineState, x.RunG D' l len f st'.data →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      reg st'.data .rsp = x.F → (∀ r ∈ L.keep, reg st'.data r = reg st.data r) →
      (∀ p ∈ L.rl, reg st'.data p.1 = rw p.2) →
      (∀ p ∈ B.regs, reg st'.data p.1 = p.2.eval (B.envAt k g st'.data)) ∧ P' g st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) st := by
  have hR := geo.runs
  have hlt := hx.bf_lt hrun.rtIn hb
  have hpc := geo.pcPos
  have hN : 0 < 2 ^ x.gp.g * K := Nat.mul_pos (Nat.two_pow_pos _) geo.kPos
  have hsl : ∀ s ∈ L.slots, s + 64 ≤ 560 := fun s h ↦ by
    have := (wf_facts C).1 s h; unfold frN at this; omega
  let y : PArgs := ⟨x.F, x.Sc, x.w + BitVec.ofNat 64 (8 * base), a, x.gp.step * x.gp.numNtts, ps, pc, K, 2 ^ x.gp.g,
    st.data.dmem, winPiece x.gp row lane x.w pc, bufPiece a pc, fun r ↦ reg st.data r, rw⟩
  have hfok : FOk y L.slots L.reads := hx.fok hA hAr hg hgw hrun rfl rfl rfl hsl
    (pieces_drain geo.pl hR hx.win_nw (hx.bf_win hrun.rtIn hb) (hx.win_stkB hsl) (hx.bf_stkB hrun.rtIn hb hsl)) hpc
    hlt hN (fun q hq i hi ↦ .inr (win_piece geo.pl hR hq (inRange_add' hi)))
    (fun q hq i hi ↦ .inl (hb.piece hq (inRange_add' hi))) (fun q hq ↦ hx.winPiece_nw geo.pl hR hpc hq)
    (fun q hq ↦ hb.piece_nw hpc hq) hrd
  have hO : POk L y := { hfok with
    kPos := geo.kPos, dstE := fun i _ j hj ↦ geo.dst hj, srcE := fun _ _ ↦ rfl
    eW := eW, eRW := eRW, eRB := eRB, eST := eST }
  have h0 : PRow L y 0 st.data := by
    refine ⟨Nat.two_pow_pos _, hr.rsp, ⟨hr.pc, hr.by_, hr.st, fun _ _ ↦ rfl⟩, hr.rem, hr.dstH.trans ?_,
      hr.srcH.trans ?_, hrun.df, ?_⟩
    · show _ = x.w + BitVec.ofNat 64 (8 * base) + BitVec.ofNat 64 (8 * (0 * (x.gp.step * x.gp.numNtts)))
      rw [Nat.zero_mul, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show a = a + BitVec.ofNat 64 (8 * (0 * (K * pc)))
      rw [Nat.zero_mul, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [Nat.zero_mul]; exact Copied.zero
  refine (piece_loop hp C hO hcpy h0 (hiA ▸ hA.pc)).bind fun st' ⟨hpc', hF⟩ ↦ .done _ ?_
  have hC : Copied st.data.dmem (winPiece x.gp row lane x.w pc) (bufPiece a pc) (8 * pc) (StkB x.F x.Sc L.slots)
      (2 ^ x.gp.g * K) st'.data.dmem := hF.mem
  have hrun' := hx.drained hrun geo.pl hR hLG hD hsl hC hF.df
  obtain ⟨hreg, hP⟩ := cont st' hrun' (fun p hp ↦ hx.line_kept hrun.rtIn geo.pl hR hsl hC hp) hF.rsp hF.keep hF.rl
  exact ⟨g, hx.arrive hA hg hrun hs (hiB ▸ hpc') hC.kept hC.same (fun p h ↦ h.elim
    (fun ⟨q, hq, h⟩ ↦ .inr (.inr (win_piece geo.pl hR hq h))) .inl) hrun' hreg hP⟩

/-- **A gather** between two cuts: a group's rows of `pc` words to the buffer `a`. -/
theorem Ok.gaSeg {L : GatherSite} (C : L.Code code) (hcpy : MemcpySpec x.Sc) (hs : segOk A B [] = true)
    (hgw : ⟨2, 0, 8, .label "memcpy"⟩ ∈ A.words) (hiA : A.i = L.head)
    (hiB : B.i = L.exit) (geo : Geo x.gp row lane 1 pc ps base) (hb : Bf l st.data.dmem a (2 ^ x.gp.g * 1 * pc))
    (hD : ∀ t < 2 ^ x.gp.g * 1 * pc, ¬ D (row t) (lane t))
    (hr : x.GRegs L pc base a st.data) {rw : Nat → BitVec 64}
    (hrd : ∀ o ∈ L.reads, Wd st.data.dmem (x.F + BitVec.ofNat 64 o) (rw o))
    (ePc : ∀ o, L.oPc = some o → rw o = BitVec.ofNat 64 pc)
    (eSt : ∀ o, L.st = .inr o → rw o = BitVec.ofNat 64 (8 * (x.gp.step * x.gp.numNtts)))
    (cont : ∀ st' : MachineState, x.RunG D l len f st'.data →
      (∀ t < 2 ^ x.gp.g * 1 * pc,
        BytesAt st'.data.dmem (Commit.off a (8 * t)) (x.f0 (row t) (lane t)).toBytes) →
      reg st'.data .rsp = x.F →
      (∀ p ∈ B.regs, reg st'.data p.1 = p.2.eval (B.envAt k g st'.data)) ∧ P' g st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) st := by
  have hR := geo.runs
  have hlt := hx.bf_lt hrun.rtIn hb
  have hpc := geo.pcPos
  have hnn := nil_slots
  have hN : 0 < 2 ^ x.gp.g * 1 := Nat.mul_pos (Nat.two_pow_pos _) Nat.one_pos
  let y : PArgs := ⟨x.F, x.Sc, a, x.w + BitVec.ofNat 64 (8 * base), x.gp.step * x.gp.numNtts, ps, pc, 1, 2 ^ x.gp.g,
    st.data.dmem, bufPiece a pc, winPiece x.gp row lane x.w pc, fun r ↦ reg st.data r, rw⟩
  have hsrc : ∀ q, winPiece x.gp row lane x.w pc q = x.w + BitVec.ofNat 64 (8 * base) +
      BitVec.ofNat 64 (8 * (q * (x.gp.step * x.gp.numNtts))) := fun q ↦ by
    have := geo.dst (w := x.w) (i := q) (j := 0) Nat.one_pos
    rwa [Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at this
  have hfok : FOk y [] L.reads := hx.fok hA hAr hg hgw hrun rfl rfl rfl hnn
    (pieces_gather geo.pl hR hx.win_nw hb.nw (hx.bf_win hrun.rtIn hb) (hx.win_stkB hnn) (hx.bf_stkB hrun.rtIn hb hnn))
    hpc hlt hN (fun q hq i hi ↦ .inl (hb.piece hq (inRange_add' hi)))
    (fun q hq i hi ↦ .inr (win_piece geo.pl hR hq (inRange_add' hi))) (fun q hq ↦ hb.piece_nw hpc hq)
    (fun q hq ↦ hx.winPiece_nw geo.pl hR hpc hq) hrd
  have hO : GOk L y := { hfok with
    kE := rfl, dstE := fun _ _ ↦ rfl, srcE := fun q _ ↦ hsrc q, ePc := ePc, eSt := eSt }
  have h0 : GRow L y 0 st.data := by
    refine ⟨Nat.two_pow_pos _, hr.rsp, ⟨hr.st, hr.ind, fun _ _ ↦ rfl⟩, hr.pc, hr.rem, hr.dst.trans ?_,
      hr.src.trans ?_, hrun.df, Copied.zero⟩
    · show a = a + BitVec.ofNat 64 (8 * (0 * pc))
      rw [Nat.zero_mul, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · refine Eq.symm ((hsrc 0).trans ?_)
      rw [Nat.zero_mul, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (gather_loop hp C hO hcpy h0 (hiA ▸ hA.pc)).bind fun st' ⟨hpc', hF⟩ ↦ .done _ ?_
  have hC : Copied st.data.dmem (bufPiece a pc) (winPiece x.gp row lane x.w pc) (8 * pc) (StkB x.F x.Sc [])
      (2 ^ x.gp.g * 1) st'.data.dmem := by rw [Nat.mul_one]; exact hF.mem
  obtain ⟨hrun', hbuf⟩ := hx.gathered hrun geo.pl hR hb hD hnn hC hF.df
  obtain ⟨hreg, hP⟩ := cont st' hrun' hbuf hF.rsp
  exact ⟨g, hx.arrive hA hg hrun hs (hiB ▸ hpc') hC.kept hC.same (fun p h ↦ h.elim
    (fun ⟨q, hq, h⟩ ↦ .inr (.inl (hb.piece hq h))) .inl) hrun' hreg hP⟩

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
