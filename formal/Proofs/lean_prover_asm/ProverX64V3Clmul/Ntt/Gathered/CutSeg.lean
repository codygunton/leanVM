module

public import ProverX64V3Clmul.Ntt.Gathered.Segments

/-!
# `GatheredPass::run`'s task closure: a drain between the cuts `Cuts` states

`strCutOk`, `plCutOk`: that the registers and the words a copy of a drain reads are the ghosts `60` to `68` the drains'
heads name, and the exit cut's are kept or reloaded; decided on the cuts. `Ok.strCut`, `Ok.plCut`: the drain's segment
from the ghosts' values.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- A frame's word above RSP among a cut's words. -/
def hasW (A : Cut2) (o : Nat) (v : Sym) : Bool := decide (⟨0, o + 56, 8, v⟩ ∈ A.words) && decide (o < 500)

/-- **A streamed drain's cuts**: the head's ghosts, the exit's registers. -/
def strCutOk (L : StreamSite) (A B : Cut2) : Bool :=
  segOk A B [] && decide (A.i = L.head) && decide (B.i = L.exit) && decide (A.S.reg .rsp = some (.ptr 0 56)) &&
    decide (A.S.reg .rax = some (.var 60)) && decide (A.S.reg .rcx = some (.var 61)) &&
    decide (A.S.reg .rdx = some (.var 62)) && decide (A.S.reg .rsi = some (.bin .shl .W64 (.var 61) (.lit 6))) &&
    decide (A.S.reg L.c = some (.var 63)) && decide (A.S.reg L.e = some (.var 64)) &&
    (match L.st with
      | some r => decide (A.S.reg r = some (.var 65))
      | none => !L.reload) &&
    (L.reload || decide (A.S.reg .r15 = some (.var 20))) &&
    hasW A L.fo (if L.st.isNone then .var 65 else .var 20) &&
    B.regs.all fun p ↦ decide (p = (.rsp, .ptr 0 56) ∨ p = (.r15, .var 20)) ||
      (L.keep.any (fun r ↦ decide (r = p.1)) && decide (A.S.reg p.1 = some p.2) && ghostOnly p.2)

/-- The frame's word at `o` above RSP in a list of words. -/
def wordV (ws : List Write) (o : Nat) : Sym :=
  ((ws.find? fun w ↦ w.r == 0 && w.off == o + 56 && w.n == 8).map (·.v)).getD (.lit 0)

/-- **A plain drain's cuts**: the head's ghosts, the exit's registers. -/
def plCutOk (L : PieceSite) (A B : Cut2) : Bool :=
  segOk A B L.slots && decide (A.i = L.head) && decide (B.i = L.exit) && decide (A.S.reg .rsp = some (.ptr 0 56)) &&
    decide (⟨2, 0, 8, .label "memcpy"⟩ ∈ A.words) &&
    decide (A.S.reg L.rem = some (.var 60)) && decide (A.S.reg L.dstH = some (.var 62)) &&
    decide (A.S.reg L.srcH = some (.var 64)) && decide (A.S.reg L.pc = some (.var 66)) &&
    decide (A.S.reg L.by_ = some (.bin .mul .W64 (.var 66) (.lit 8))) && decide (A.S.reg L.st = some (.var 67)) &&
    L.reads.all (fun o ↦ hasW A o (wordV A.words o)) && decide (wordV A.words L.oW = .var 68) &&
    decide (wordV A.words L.oRW = .var 61) && decide (wordV A.words L.oRB = .bin .mul .W64 (.var 61) (.lit 8)) &&
    decide (wordV A.words L.oST = .var 65) &&
    B.regs.all fun p ↦ decide (p = (.rsp, .ptr 0 56)) || (ghostOnly p.2 &&
      (L.keep.any (fun r ↦ decide (r = p.1)) && decide (A.S.reg p.1 = some p.2) ||
        L.rl.any fun r ↦ decide (r.1 = p.1 ∧ wordV A.words r.2 = p.2)))

namespace GCtx

variable (x : GCtx)

/-- **A streamed drain's ghosts**: rows of `K` lines from word `base` of the window, from the buffer `a`. -/
structure SGh (K base : Nat) (a : BitVec 64) (g : Nat → BitVec 64) : Prop where
  g60 : g 60 = w64 (2 ^ x.gp.g * K)
  g61 : g 61 = w64 K
  g62 : g 62 = x.w + w64 (8 * base)
  g63 : g 63 = 0
  g64 : g 64 = a
  g65 : g 65 = w64 (x.gp.step * x.gp.numNtts)

/-- **A plain drain's ghosts**: rows of `K` pieces of `pc` words, `ps` words apart in the window. -/
structure PGh (K pc ps base : Nat) (a : BitVec 64) (g : Nat → BitVec 64) : Prop where
  g60 : g 60 = w64 (2 ^ x.gp.g * (K * pc))
  g61 : g 61 = w64 (K * pc)
  g62 : g 62 = x.w + w64 (8 * base)
  g64 : g 64 = a
  g65 : g 65 = w64 (8 * (x.gp.step * x.gp.numNtts))
  g66 : g 66 = w64 pc
  g67 : g 67 = w64 (8 * ps)
  g68 : g 68 = w64 (K * pc)

end GCtx

end

public section

/-- `n · 8` as the code's product. -/
theorem ev_mul8 [Kraken.Labels] {E : Env} {s : Sym} {n : Nat} (h : s.eval E = BitVec.ofNat 64 n) :
    (Sym.bin .mul .W64 s (.lit 8)).eval E = BitVec.ofNat 64 (8 * n) := by
  rw [ev_mul, h, ev_lit, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- `n << 6`. -/
theorem ev_shl6 [Kraken.Labels] {E : Env} {s : Sym} {n : Nat} (h : s.eval E = BitVec.ofNat 64 n) :
    (Sym.bin .shl .W64 s (.lit 6)).eval E = BitVec.ofNat 64 (64 * n) := by
  show BinOp.apply .shl .W64 (s.eval E) (BitVec.ofNat 64 6) = _
  rw [h]
  have hc : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft]
  show (n % 2 ^ 64) <<< 6 % 2 ^ 64 = 64 * n % 2 ^ 64
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_mod_mod]

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok) {code : List Directive} {k : Nat} (hp : Placed code k)
  {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
  {row lane : Nat → Nat} {K pc ps base : Nat} {a : BitVec 64}

omit hx in
include hA in
/-- A register of the head, from the cut. -/
theorem At2_reg {r : Reg64} {v : Sym} (h : A.S.reg r = some v) : reg st.data r = v.eval (A.envAt k g st.data) :=
  hA.m.regs r v h

omit [Host] hx in
/-- RSP in the frame. -/
theorem rsp_eval [Kraken.Labels] {E : Env} (h : E.base 0 = x.fb) : (Sym.ptr 0 56).eval E = x.F := by
  show E.base 0 + BitVec.ofInt 64 56 = _
  rw [h]; rfl

include hx hp hA hg hrun

/-- **A streamed drain** from its head's ghosts. -/
theorem Ok.strCut {L : StreamSite} (C : L.Code code) (hc : strCutOk L A B = true) (hstr : x.stream = true)
    (geo : Geo x.gp row lane K 8 ps base) (h8 : ∀ q, lane (q * 8) % 8 = 0)
    (hb : Bf l st.data.dmem a (2 ^ x.gp.g * K * 8))
    (hLG : ∀ t < 2 ^ x.gp.g * K * 8, BytesAt st.data.dmem (Commit.off a (8 * t)) (x.LG (row t) (lane t)).toBytes)
    (hD : ∀ i < x.gp.held, ∀ j < x.n, D' (x.gp.firstRow + i) j ↔ D (x.gp.firstRow + i) j ∨
      ∃ t < 2 ^ x.gp.g * K * 8, row t = x.gp.firstRow + i ∧ lane t = j)
    (hps : (184, ps) ∈ gpassWords x.gp x.src x.stream) (hv : x.SGh K base a g)
    (cont : ∀ st' : MachineState, x.RunG D' l len f st'.data →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      P' g st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) st := by
  simp only [strCutOk, hasW, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true] at hc
  obtain ⟨hs, hiA, hiB, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hBr⟩ := hc
  have hs' := hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs'
  have hAr := hs'.1; have hBrs := hs'.2.1
  have hgp : g 20 = x.pass := hg.2.2.2.2.1
  have hb0 := base_rsG (k := k) hAr hg st.data (r := 0) rfl
  have R := fun {r v} (h : A.S.reg r = some v) ↦ At2_reg hA h
  refine hx.strSeg hp hA hg hrun C hs hiA hiB hstr geo h8 hb hLG hD hps ⟨(R r1).trans (rsp_eval hb0),
    (R r2).trans hv.g60, (R r3).trans hv.g61, (R r4).trans hv.g62, (R r5).trans (ev_shl6 hv.g61), (R r6).trans hv.g63,
    (R r7).trans hv.g64, fun r hr ↦ ?_, fun hr ↦ ?_⟩ (hx.word hA hAr hg r10 (by omega)) r11 (fun h ↦ ?_) (fun h ↦ ?_)
    fun st' h1 h2 h3 h4 h5 ↦ ⟨fun p hp ↦ ?_, cont st' h1 h2⟩
  · rw [hr] at r8
    exact (R (of_decide_eq_true r8)).trans hv.g65
  · exact (R (r9.resolve_left (by rw [hr]; decide))).trans hgp
  · rw [h]; exact hv.g65
  · cases hst : L.st with
    | some r => exact hgp
    | none => rw [hst, h] at r8; cases r8
  · rcases hBr p hp with (rfl | rfl) | ⟨⟨r, hr, e1⟩, e2, e3⟩
    · exact h3.trans (rsp_eval (base_rsG (k := k) hBrs hg st'.data (r := 0) rfl)).symm
    · exact h4.trans hgp.symm
    · rw [← e1] at e2 ⊢
      exact (h5 _ hr).trans ((R e2).trans
        (ghostOnly_eval (env := A.envAt k g st.data) (env' := B.envAt k g st'.data) rfl _ e3))

omit hx hp hrun in
/-- A frame's word of the head. -/
theorem Ok.wordAt (hx : x.Ok) (hAr : A.rs = rsG) {o : Nat} (h : hasW A o (wordV A.words o) = true) :
    Wd st.data.dmem (x.F + BitVec.ofNat 64 o) ((wordV A.words o).eval (A.envAt k g st.data)) := by
  simp only [hasW, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hx.word hA hAr hg h.1 (by omega)

/-- **A plain drain** from its head's ghosts. -/
theorem Ok.plCut {L : PieceSite} (C : L.Code code) (hcpy : MemcpySpec x.Sc) (hc : plCutOk L A B = true)
    (geo : Geo x.gp row lane K pc ps base) (hb : Bf l st.data.dmem a (2 ^ x.gp.g * K * pc))
    (hLG : ∀ t < 2 ^ x.gp.g * K * pc, BytesAt st.data.dmem (Commit.off a (8 * t)) (x.LG (row t) (lane t)).toBytes)
    (hD : ∀ i < x.gp.held, ∀ j < x.n, D' (x.gp.firstRow + i) j ↔ D (x.gp.firstRow + i) j ∨
      ∃ t < 2 ^ x.gp.g * K * pc, row t = x.gp.firstRow + i ∧ lane t = j)
    (hv : x.PGh K pc ps base a g)
    (cont : ∀ st' : MachineState, x.RunG D' l len f st'.data →
      (∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      P' g st'.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) st := by
  simp only [plCutOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true] at hc
  obtain ⟨hs, hiA, hiB, r1, hgw, r2, r3, r4, r5, r6, r7, hrd, e1, e2, e3, e4, hBr⟩ := hc
  have hs' := hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs'
  have hAr := hs'.1; have hBrs := hs'.2.1
  have hb0 := base_rsG (k := k) hAr hg st.data (r := 0) rfl
  have R := fun {r v} (h : A.S.reg r = some v) ↦ At2_reg hA h
  refine hx.plSeg hp hA hAr hg hrun C hcpy hs hgw hiA hiB geo hb hLG hD ⟨(R r1).trans (rsp_eval hb0),
    (R r5).trans hv.g66, (R r6).trans (ev_mul8 hv.g66), (R r7).trans hv.g67, (R r2).trans hv.g60, (R r3).trans hv.g62,
    (R r4).trans hv.g64⟩ (rw := fun o ↦ (wordV A.words o).eval (A.envAt k g st.data))
    (fun o ho ↦ Ok.wordAt hA hg hx hAr (hrd o ho)) (by rw [e1]; exact hv.g68) (by rw [e2]; exact hv.g61)
    (by rw [e3]; exact ev_mul8 hv.g61) (by rw [e4]; exact hv.g65)
    fun st' h1 h2 h3 h4 h5 ↦ ⟨fun p hp ↦ ?_, cont st' h1 h2⟩
  rcases hBr p hp with rfl | ⟨e0, ⟨⟨r, hr, e1⟩, e2⟩ | ⟨q, hq, e1, e2⟩⟩
  · exact h3.trans (rsp_eval (base_rsG (k := k) hBrs hg st'.data (r := 0) rfl)).symm
  · rw [← e1] at e2 ⊢
    exact (h4 _ hr).trans ((R e2).trans
      (ghostOnly_eval (env := A.envAt k g st.data) (env' := B.envAt k g st'.data) rfl _ e0))
  · rw [← e1]
    refine (h5 q hq).trans ?_
    rw [e2]
    exact ghostOnly_eval (env := A.envAt k g st.data) (env' := B.envAt k g st'.data) rfl _ e0

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
