module

public import ProverAsm.Bus.X64.Table.Prove.Msg.State
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import ProverAsm.Bus.X64.Table.Jobs.Basic
import ProverAsm.Bus.X64.Table.Prove.Msg.SplatWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SplatWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.HeldWalk
import ProverAsm.Bus.X64.Table.Prove.Msg.Turn
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Bus.X64.Table.Jobs.Words
import ProverAsm.Bus.X64.Table.Jobs.FoldMem
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The coefficients of a linear form in eight lanes (1506 to 1521, and 1594 to 1609)

`splat_loop`: the loop copies the form's terms, which lie in a held block, to another held block. The registers keep their values but for RDX, RSI, RDI, and nothing else in memory changes.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverX64V3Clmul.Field.Powers (xr eval_xr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- **The two places of the loop**: its head, its end, and the register with the source. -/
def SplatLoop (i j : Nat) (src : Reg64) : Prop := i = 1506 ∧ j = 1521 ∧ src = .r15 ∨ i = 1594 ∧ j = 1609 ∧ src = .r10

/-- The state at the head of the loop, `t` terms copied from `s` to `q`. `m0` is the state at its start. -/
structure SplatAt [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own bs : List (BitVec 64 × Nat)) (l : Lin) (q : BitVec 64) (t : Nat) (m m' : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ' lines own m'
  stay : Stay c [] bs m m'
  regs : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → reg m' r = reg m r
  rdx : reg m' .rdx = BitVec.ofNat 64 (16 + 32 * t)
  rsi : reg m' .rsi = BitVec.ofNat 64 (l.length - t)
  done : SplatsAt m'.dmem q (l.take t)

end

/-- The words of a place after the walk. -/
abbrev splatOk (i : Nat) (src : Reg64) (S : SState) : Bool :=
  hasWord (splatT i src) S 2 0 (.var 25) && (List.range 2).all fun h ↦ (List.range 4).all fun p ↦ hasWord (splatT i src) S 2 (64 + 96 * h + 8 * p) (.var 26) && hasWord (splatT i src) S 2 (96 + 96 * h + 8 * p) (.var 27) &&
    hasWord (splatT i src) S 2 (128 + 96 * h + 8 * p) (.var 28)

/-- **Eight equal lanes**, by words. -/
theorem x8_const {d : DataMem} {a : BitVec 64} {e : E} (h : ∀ h < 2, ∀ p < 4, ProverAsm.Runtime.WordAt d (off a (96 * h + 8 * p)) 8 (ProverAsm.Mle.F192.ofE e).c0.toNat ∧
    ProverAsm.Runtime.WordAt d (off a (32 + 96 * h + 8 * p)) 8 (ProverAsm.Mle.F192.ofE e).c1.toNat ∧ ProverAsm.Runtime.WordAt d (off a (64 + 96 * h + 8 * p)) 8 (ProverAsm.Mle.F192.ofE e).c2.toNat) :
    ProverAsm.Contract.Bus.Callees.X8At d a fun _ ↦ e := by
  refine ProverAsm.Bus.X64.Table.x8At_iff.2 ⟨fun _ ↦ ProverAsm.Mle.F192.ofE e, fun l hl c hc ↦ ?_, fun l _ ↦ rfl⟩
  obtain ⟨h0, h1, h2⟩ := h (l / 4) (by omega) (l % 4) (by omega)
  have w := fun {o : Nat} {v : BitVec 64} (hw : ProverAsm.Runtime.WordAt d (off a o) 8 v.toNat) ↦ (by have := ProverAsm.Bus.X64.Table.wAt_of_wordAt hw; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this : ProverAsm.Bus.X64.Table.WAt d a o v)
  unfold ProverAsm.Bus.X64.Table.vecO
  match c, hc with
  | 0, _ => rw [show 96 * (l / 4) + (32 * 0 + 8 * (l % 4)) = 96 * (l / 4) + 8 * (l % 4) by omega]; exact w h0
  | 1, _ => rw [show 96 * (l / 4) + (32 * 1 + 8 * (l % 4)) = 32 + 96 * (l / 4) + 8 * (l % 4) by omega]; exact w h1
  | 2, _ => rw [show 96 * (l / 4) + (32 * 2 + 8 * (l % 4)) = 64 + 96 * (l / 4) + 8 * (l % 4) by omega]; exact w h2

section
variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own bs : List (BitVec 64 × Nat)} {l : Lin} {k i j : Nat} {src : Reg64}

omit [Host] in
theorem num_pred {n : Nat} (h : 1 ≤ n) (hn : n < 2 ^ 64) : BinOp.sub.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := by
  rw [sub64]
  apply BitVec.eq_of_toNat_eq
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word hn]; exact h), ofNat_word hn, ofNat_word (show n - 1 < 2 ^ 64 by omega)]
  rfl

omit [Host] in
/-- The offset of a term, as the code computes it. -/
theorem splat_offs {s0 q : BitVec 64} {t : Nat} : BinOp.add.apply .W64 s0 (BitVec.ofNat 64 (16 + 32 * t)) = off s0 (32 * t) + BitVec.ofInt 64 16 ∧
    BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 (16 + 32 * t)) (BitVec.ofNat 64 8)) = off q (256 * t) + BitVec.ofInt 64 128 := by
  rw [add64, add64, mul64, ← BitVec.ofNat_mul, off, off, BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, show BitVec.ofInt 64 128 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show 16 + 32 * t = 32 * t + 16 by omega, show (32 * t + 16) * 8 = 256 * t + 128 by omega]
  exact ⟨rfl, rfl⟩

/-- **A term.** -/
theorem splat_turn (hij : SplatLoop i j src) (H : HomeC c) (hp : Placed tableCode k) {s q : BitVec 64} {bl : BitVec 64 × Nat} {m : MachineData} {s0 st : MachineState} {t : Nat} {R : MachineState → Prop} (ht : t < l.length)
    (hbl : bl ∈ bs ∧ bl.1 = s ∧ 32 * l.length ≤ bl.2) (hq : (q, 256 * l.length) ∈ own) (hq32 : q.toNat % 32 = 0) (hbs : ∀ b ∈ bs, b ∈ own ∧ b ≠ (q, 256 * l.length)) (hl : LinAt m.dmem s l)
    (hbp : reg m .rbp = rspOf c.m0 - 8#64) (hs : reg m src = s) (hax : reg m .rax = q) (h : SplatAt c σ' lines own bs l q t m st.data) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st', SplatAt c σ' lines own bs l q (t + 1) m st'.data → Reaches s0 st' → (t + 1 < l.length ∧ st'.pc = Host.addrOf (k + i) ∨ t + 1 = l.length ∧ st'.pc = Host.addrOf (k + j)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hb1, hb2, hb3⟩ := hbl
  have hk := h.kept
  have hbo := (hbs bl hb1).1
  have lq := own_live hk hq
  have ls := own_live hk hbo
  have hw := lq.2.1
  have hw' := ls.2.1
  unfold NoWrap at hw hw'
  simp only at hw
  have h56 : 256 * l.length < 2 ^ 56 := lq.2.2.2.1
  have es : (off s (32 * t)).toNat = s.toNat + 32 * t := toNat_add_ofNat _ _ (by rw [hb2] at hw'; omega)
  have eq : (off q (256 * t)).toNat = q.toNat + 256 * t := toNat_add_ofNat _ _ (by omega)
  have s1 : Seen c.S c.m0 st.data.dmem (off s (32 * t), 32) := hb2 ▸ (own_seen H hk hbo).part (o := 32 * t) (k := 32) (by omega) (by decide)
  have s2 : Seen c.S c.m0 st.data.dmem (off q (256 * t), 256) := (own_seen H hk hq).part (o := 256 * t) (k := 256) (by simp only; omega) (by decide)
  have i1 : ∀ x, InRange (off s (32 * t)) 32 x → InRange bl.1 bl.2 x := fun x hx ↦ by
    rw [inRange_iff (by rw [es, ← hb2]; omega), es] at hx
    rw [hb2] at hw' ⊢
    exact (inRange_iff hw').mpr (by omega)
  have i2 : ∀ x, InRange (off q (256 * t)) 256 x → InRange q (256 * l.length) x := fun x hx ↦ by
    rw [inRange_iff (by rw [eq]; omega), eq] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  have hap : Apart (off s (32 * t)) 32 (off q (256 * t)) 256 := ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) s1.noWrap s2.noWrap fun x hx hx' ↦ (hbs bl hb1).2 (own_eq hk hbo hq (i1 x hx) (i2 x hx'))
  obtain ⟨t1, t2⟩ := hl t ht
  have keep : ∀ o n, o + n ≤ 32 → Same m.dmem st.data.dmem (off s (32 * t + o)) n := fun o n ho ↦ by
    have := (h.stay.blocks.same hb1 (le_refl _)).part (32 * t + o) n (by omega)
    rwa [hb2] at this
  have t1 := usize_keep t1 (keep 0 8 (by decide))
  have t2 := t2.keep (keep 8 24 (by decide))
  have hnw : NoWrap (off s (32 * t + 8)) 24 := by
    have e : (off s (32 * t + 8)).toNat = s.toNat + (32 * t + 8) := toNat_add_ofNat _ _ (by rw [hb2] at hw'; omega)
    unfold NoWrap
    rw [e]
    rw [hb2] at hw'
    omega
  obtain ⟨x0, x1, x2⟩ := ea_words (p := off s (32 * t)) (o := 8) (by rw [off_off]; exact ProverX64V3Clmul.Mle.MleEval.eAt_of_bytes hnw t2)
  let x := ProverAsm.Mle.F192.ofE l[t].2
  let vs : List (BitVec 64) := [off s (32 * t), off q (256 * t), BitVec.ofNat 64 (16 + 32 * t), BitVec.ofNat 64 (l.length - t), q, s, BitVec.ofNat 64 l[t].1, x.c0, x.c1, x.c2]
  obtain ⟨o1, o2⟩ := splat_offs (s0 := s) (q := q) (t := t)
  let A := splatT i src
  let env := A.envAt k (gh c vs) st.data
  have hreg : (A.regions (gh c vs))[2]? = some (off q (256 * t), 256) := rfl
  have key : ∀ (st1 : MachineState) (S : SState), Match env S st1.data → splatOk i src S = true → S.reg .rdx = some (.bin .add .W64 (.lit 32) (.var 21)) → S.reg .rsi = some (.bin .sub .W64 (.var 22) (.lit 1)) →
      (∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → reg st1.data r = reg st.data r) → KeptC c (depth c.m0) σ' lines own st1.data → Stay c [] bs st.data st1.data →
      (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off q (256 * t)) 256 x → st1.data.dmem.get? x = st.data.dmem.get? x) → SplatAt c σ' lines own bs l q (t + 1) m st1.data := by
    intro st1 S hM hok r1 r2 r3 k1 s' same
    refine ⟨k1, h.stay.trans s' fun _ h ↦ h, fun r a1 a2 a3 ↦ (r3 r a1 a2 a3).trans (h.regs r a1 a2 a3), (hM.regs _ _ r1).trans ?_, (hM.regs _ _ r2).trans ?_, fun u hu ↦ ?_⟩
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (16 + 32 * t)) = _
      rw [add64, ← BitVec.ofNat_add, show 32 + (16 + 32 * t) = 16 + 32 * (t + 1) by omega]
    · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (l.length - t)) (BitVec.ofNat 64 1) = _
      rw [num_pred (by omega) (by omega), Nat.sub_sub]
    rw [List.length_take] at hu
    rw [List.getElem_take]
    rcases Nat.lt_or_ge u t with hlt | hge
    · obtain ⟨d1, d2⟩ := h.done u (by rw [List.length_take]; omega)
      rw [List.getElem_take] at d1 d2
      have sm : ∀ o n, o + n ≤ 256 → Same st.data.dmem st1.data.dmem (off q (256 * u + o)) n := fun o n ho ↦ Same.of_range fun x hx ↦ by
        have e : (off q (256 * u + o)).toNat = q.toNat + (256 * u + o) := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by rw [e]; omega), e] at hx
        refine same x (hk.own_stk H hq (show InRange q (256 * l.length) x from (inRange_iff (by omega)).mpr (by omega))) fun hy ↦ ?_
        rw [inRange_iff (by rw [eq]; omega), eq] at hy
        omega
      exact ⟨usize_keep d1 (sm 0 8 (by decide)), x8_keep d2 (sm 64 192 (by decide))⟩
    · obtain rfl : u = t := by omega
      simp only [splatOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      obtain ⟨o0, o3⟩ := hok
      have w0 := leaf_word hM o0 hreg
      have cv : ∀ o, off q (256 * u) + BitVec.ofNat 64 o = off q (256 * u + o) := fun o ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨usizeAt_of_wordAt ?_ t1.1, x8_const fun h' hh p hp ↦ ?_⟩
      · have e : (BitVec.ofNat 64 l[u].1).toNat = l[u].1 := ofNat_word t1.1
        rw [cv] at w0
        exact e ▸ w0
      · obtain ⟨⟨y0, y1⟩, y2⟩ := o3 h' hh p hp
        have z0 := leaf_word hM y0 hreg
        have z1 := leaf_word hM y1 hreg
        have z2 := leaf_word hM y2 hreg
        rw [cv] at z0 z1 z2
        rw [off_off, off_off, off_off]
        refine ⟨?_, ?_, ?_⟩
        · rw [show 256 * u + 64 + (96 * h' + 8 * p) = 256 * u + (64 + 96 * h' + 8 * p) by omega]; exact z0
        · rw [show 256 * u + 64 + (32 + 96 * h' + 8 * p) = 256 * u + (96 + 96 * h' + 8 * p) by omega]; exact z1
        · rw [show 256 * u + 64 + (64 + 96 * h' + 8 * p) = 256 * u + (128 + 96 * h' + 8 * p) by omega]; exact z2
  have hbp' : reg st.data .rbp = rspOf c.m0 - 8#64 := (h.regs .rbp (by decide) (by decide) (by decide)).trans hbp
  have hax' : reg st.data .rax = q := (h.regs .rax (by decide) (by decide) (by decide)).trans hax
  have hdisj : ∀ b ∈ bs, b ∈ own ∧ ∀ x, InRange b.1 b.2 x → ¬ InRange (off q (256 * t)) 256 x := fun b hb ↦ ⟨(hbs b hb).1, fun x hx hx' ↦ (hbs b hb).2 (own_eq hk (hbs b hb).1 hq hx (i2 x hx'))⟩
  have hsrc' : reg st.data src = s := by
    rcases hij with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact (h.regs _ (by decide) (by decide) (by decide)).trans hs
  have bw : ∀ (_ v : Nat), ProverAsm.Runtime.WordAt st.data.dmem (off s (32 * t)) 8 v → ByteWord st.data.dmem (off s (32 * t) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 v) := fun _ v hw ↦ by
    rw [show off s (32 * t) + BitVec.ofNat 64 0 = off s (32 * t) from BitVec.add_zero _]; exact .ofNat hw
  have hb31 : ∀ p ∈ A.bounds, (p.1.eval env).toNat < p.2 := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    show ((off q (256 * t) + BitVec.ofInt 64 0) &&& 31#64).toNat < 1
    rw [add_ofInt_zero, BitVec.toNat_and, show (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, eq]
    omega
  have test : ∀ b, (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (l.length - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = b → decide (t + 1 < l.length) = b := fun b hb ↦ by
    rw [num_pred (by omega) (by omega), eq64] at hb
    rw [← hb]
    by_cases h1 : t + 1 < l.length
    · rw [decide_eq_true h1, decide_eq_false fun e ↦ ?_]
      · rfl
      have := congrArg BitVec.toNat e
      rw [ofNat_word (by omega)] at this
      exact absurd this (by show ¬ l.length - t - 1 = 0; omega)
    · rw [decide_eq_false h1, show l.length - t - 1 = 0 by omega]
      rfl
  rcases hij with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have all : ∀ (lf : Leaf), lf.S = wSplatL.S0 → ∀ st1, lf.Holds env k st1 → KeptC c (depth c.m0) σ' lines own st1.data → Stay c [] bs st.data st1.data →
        (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off q (256 * t)) 256 x → st1.data.dmem.get? x = st.data.dmem.get? x) → SplatAt c σ' lines own bs l q (t + 1) m st1.data := fun lf e st1 hl' k1 s' same ↦ by
      refine key st1 lf.S hl'.1 (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (fun r h1 h2 h3 ↦ ?_) k1 s' same
      have rg := fun {q v} (hx : wSplatL.S0.reg q = some v) ↦ tmpl_reg hl' (e ▸ hx)
      cases r
      case rdx => exact absurd rfl h1
      case rsi => exact absurd rfl h2
      case rdi => exact absurd rfl h3
      case rsp => exact k1.rsp.trans hk.rsp.symm
      case rbp => exact s'.rbp
      case rax => exact (rg (v := .var 23) (by decide +kernel)).trans hax'.symm
      case r15 => exact (rg (v := .var 24) (by decide +kernel)).trans hsrc'.symm
      case rbx => exact rg (v := .reg .rbx) (by decide +kernel)
      case rcx => exact rg (v := .reg .rcx) (by decide +kernel)
      case r8 => exact rg (v := .reg .r8) (by decide +kernel)
      case r9 => exact rg (v := .reg .r9) (by decide +kernel)
      case r10 => exact rg (v := .reg .r10) (by decide +kernel)
      case r11 => exact rg (v := .reg .r11) (by decide +kernel)
      case r12 => exact rg (v := .reg .r12) (by decide +kernel)
      case r13 => exact rg (v := .reg .r13) (by decide +kernel)
      case r14 => exact rg (v := .reg .r14) (by decide +kernel)
    refine held_walk (A := A) (vs := vs) [(2, 256)] (V := InRange (off q (256 * t)) 256) (fun x hx ↦ ⟨_, hq, i2 x hx⟩) H hk hbp' hp wSplatL rfl ⟨s1, s2, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩
      (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) hpc rfl
      ⟨h.rdx, h.rsi, hax', hsrc', trivial⟩ ⟨bw 0 _ (wordAt_of_usizeAt t1), x0, x1, x2, trivial⟩ trivial ⟨o1, o2, trivial⟩ (fun _ h ↦ by cases h) hb31 ⟨trivial, trivial, trivial⟩ hr
      ⟨⟨8, [], [(2, 0, 256)], depth c.m0, by decide +kernel, by omega, fun st1 hl' r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(2, 0, 256)], depth c.m0, by decide +kernel, by omega, fun st1 hl' r1 k1 s' same ↦ ?_⟩, trivial⟩
    · exact cont st1 (all _ rfl st1 hl' k1 (s' bs hdisj) same) r1 (.inl ⟨of_decide_eq_true (test true hl'.2.1.1), hl'.2.2⟩)
    · have := of_decide_eq_false (test false hl'.2.1.1)
      exact cont st1 (all _ rfl st1 hl' k1 (s' bs hdisj) same) r1 (.inr ⟨by omega, hl'.2.2⟩)
  · have all : ∀ (lf : Leaf), lf.S = wSplatR.S0 → ∀ st1, lf.Holds env k st1 → KeptC c (depth c.m0) σ' lines own st1.data → Stay c [] bs st.data st1.data →
        (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off q (256 * t)) 256 x → st1.data.dmem.get? x = st.data.dmem.get? x) → SplatAt c σ' lines own bs l q (t + 1) m st1.data := fun lf e st1 hl' k1 s' same ↦ by
      refine key st1 lf.S hl'.1 (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (fun r h1 h2 h3 ↦ ?_) k1 s' same
      have rg := fun {q v} (hx : wSplatR.S0.reg q = some v) ↦ tmpl_reg hl' (e ▸ hx)
      cases r
      case rdx => exact absurd rfl h1
      case rsi => exact absurd rfl h2
      case rdi => exact absurd rfl h3
      case rsp => exact k1.rsp.trans hk.rsp.symm
      case rbp => exact s'.rbp
      case rax => exact (rg (v := .var 23) (by decide +kernel)).trans hax'.symm
      case r10 => exact (rg (v := .var 24) (by decide +kernel)).trans hsrc'.symm
      case rbx => exact rg (v := .reg .rbx) (by decide +kernel)
      case rcx => exact rg (v := .reg .rcx) (by decide +kernel)
      case r8 => exact rg (v := .reg .r8) (by decide +kernel)
      case r9 => exact rg (v := .reg .r9) (by decide +kernel)
      case r11 => exact rg (v := .reg .r11) (by decide +kernel)
      case r12 => exact rg (v := .reg .r12) (by decide +kernel)
      case r13 => exact rg (v := .reg .r13) (by decide +kernel)
      case r14 => exact rg (v := .reg .r14) (by decide +kernel)
      case r15 => exact rg (v := .reg .r15) (by decide +kernel)
    refine held_walk (A := A) (vs := vs) [(2, 256)] (V := InRange (off q (256 * t)) 256) (fun x hx ↦ ⟨_, hq, i2 x hx⟩) H hk hbp' hp wSplatR rfl ⟨s1, s2, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩
      (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) hpc rfl
      ⟨h.rdx, h.rsi, hax', hsrc', trivial⟩ ⟨bw 0 _ (wordAt_of_usizeAt t1), x0, x1, x2, trivial⟩ trivial ⟨o1, o2, trivial⟩ (fun _ h ↦ by cases h) hb31 ⟨trivial, trivial, trivial⟩ hr
      ⟨⟨8, [], [(2, 0, 256)], depth c.m0, by decide +kernel, by omega, fun st1 hl' r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(2, 0, 256)], depth c.m0, by decide +kernel, by omega, fun st1 hl' r1 k1 s' same ↦ ?_⟩, trivial⟩
    · exact cont st1 (all _ rfl st1 hl' k1 (s' bs hdisj) same) r1 (.inl ⟨of_decide_eq_true (test true hl'.2.1.1), hl'.2.2⟩)
    · have := of_decide_eq_false (test false hl'.2.1.1)
      exact cont st1 (all _ rfl st1 hl' k1 (s' bs hdisj) same) r1 (.inr ⟨by omega, hl'.2.2⟩)

/-- **The loop.** -/
public theorem splat_loop (hij : SplatLoop i j src) (H : HomeC c) (hp : Placed tableCode k) {s q : BitVec 64} {bl : BitVec 64 × Nat} {m : MachineData} {s0 : MachineState} {R : MachineState → Prop}
    (hbl : bl ∈ bs ∧ bl.1 = s ∧ 32 * l.length ≤ bl.2) (hq : (q, 256 * l.length) ∈ own) (hq32 : q.toNat % 32 = 0) (hbs : ∀ b ∈ bs, b ∈ own ∧ b ≠ (q, 256 * l.length)) (hl : LinAt m.dmem s l)
    (hbp : reg m .rbp = rspOf c.m0 - 8#64) (hs : reg m src = s) (hax : reg m .rax = q)
    (cont : ∀ st', SplatAt c σ' lines own bs l q l.length m st'.data → Reaches s0 st' → st'.pc = Host.addrOf (k + j) → Eventually (step1 Host.exe) R st') :
    ∀ n t (st : MachineState), l.length - t = n → t < l.length → SplatAt c σ' lines own bs l q t m st.data → st.pc = Host.addrOf (k + i) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, t, _, hn, ht, _, _, _ => absurd ht (by omega)
  | n + 1, t, st, hn, ht, h, hpc, hr => splat_turn hij H hp ht hbl hq hq32 hbs hl hbp hs hax h hpc hr fun st' h' hr' hx ↦ by
    rcases hx with ⟨hlt, hpc'⟩ | ⟨e, hpc'⟩
    · exact splat_loop hij H hp hbl hq hq32 hbs hl hbp hs hax cont n (t + 1) st' (by omega) hlt h' hpc' hr'
    · exact cont st' (e ▸ h') hr' hpc'

end

#guard_axioms splat_loop

end ProverAsm.Bus.X64.Table.Prove.Msg
