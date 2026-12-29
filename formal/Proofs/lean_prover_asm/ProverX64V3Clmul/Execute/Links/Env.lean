module

public import ProverX64V3Clmul.Execute.Links.Lay
public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# `link` (x86-64): the walks' environment

`lenv F a sz st rs ro`: the environment of a machine state `st` of `link`'s body: region 0 the frame
(the 72 bytes at `F`), region 1 `self` (`sz` bytes at `a`), then the regions `rs`, those of `ro`
read-only. RSP is `F + 8` in the body.

- `Base F a sz d`: the frame and `self` data memory in `d`, not wrapping, apart.
- `lenv_wf`: the environment is well formed when `Base` holds, each further region is mapped, does
  not wrap and is apart from the frame and `self` (`Off`), and a writable one is apart from the
  other further ones.
- `match_body`: `bodyS`'s state describes a body state.
- `Exp`, `chkL`, `walk_exp`: a walk's leaves checked against the expected ones, and the walk's
  continuation given for those.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (vbyte)

@[expose] public section

/-- The environment of `st` in `link`'s body: the frame at `F`, `self` at `a`, then `rs`, `ro`
read-only. -/
abbrev lenv (F a : BitVec 64) (sz : Nat) (st : MachineData) (rs : List (BitVec 64 × Nat))
    (ro : List Nat) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, frameBytes) :: (a, sz) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- The frame and `self`: data memory, not wrapping, apart. -/
structure Base (F a : BitVec 64) (sz : Nat) (d : DataMem) : Prop where
  frame : Mapped d F frameBytes
  frameNw : NoWrap F frameBytes
  self : Mapped d a sz
  selfNw : NoWrap a sz
  apart : Apart F frameBytes a sz

/-- A further region: mapped, not wrapping, apart from the frame and `self`. -/
def Off (F a : BitVec 64) (sz : Nat) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F frameBytes b n ∧ Apart a sz b n

/-- An expected leaf: its conditions, its stop, a test of its state. -/
structure Exp where
  conds : List (SBool × Bool)
  stop : Stop
  ok : SState → Bool

/-- The leaves are the expected ones, in order. -/
def chkL : List Leaf → List Exp → Bool
  | [], [] => true
  | lf :: lv, e :: es => (lf.conds == e.conds && lf.stop == e.stop && e.ok lf.S) && chkL lv es
  | _, _ => false

/-- A walk's leaves are the expected ones. -/
def chk (r : Option (List Leaf)) (es : List Exp) : Bool :=
  match r with
  | some lv => chkL lv es
  | none => false

/-- The test of a leaf's state: RSP at the frame's offset `rsp`; R14 `self` if `s`; the registers
`ks` their atoms; the vector registers `vr`, the registers `rv` and the writes `mem` as given. -/
def ok (s : Bool) (rsp : Int) (ks : List Reg64) (vr : List (RegMm × List Sym))
    (rv : List (Reg64 × Sym)) (mem : List Write) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 rsp) && (!s || S.reg .r14 == some (.ptr 1 0)) &&
    ks.all (fun r ↦ S.reg r == some (.reg r)) && vr.all (fun p ↦ S.vreg p.1 == some p.2) &&
    rv.all (fun p ↦ S.reg p.1 == some p.2) && S.mem == mem

/-- What a leaf whose state passes `ok` says of the machine. -/
structure OkAt [Kraken.Labels] (env : Env) (s : Bool) (rsp : Int) (ks : List Reg64)
    (vr : List (RegMm × List Sym)) (rv : List (Reg64 × Sym)) (mem : List Write) (S : SState)
    (st : MachineData) : Prop where
  hm : Match env S st
  rsp : rspOf st = env.base 0 + BitVec.ofInt 64 rsp
  r14 : s = true → reg st .r14 = env.base 1
  ks : ∀ r ∈ ks, reg st r = env.regs r
  vr : ∀ p ∈ vr, VecOk env p.2 (st.zmms.get512 p.1)
  rv : ∀ p ∈ rv, reg st p.1 = p.2.eval env
  mem : S.mem = mem

end

public section

theorem Base.kept {F a : BitVec 64} {sz : Nat} {d d' : DataMem} (h : Base F a sz d)
    (hk : Kept d d') : Base F a sz d' :=
  ⟨fun i hi ↦ hk _ (h.frame i hi), h.frameNw, fun i hi ↦ hk _ (h.self i hi), h.selfNw, h.apart⟩

theorem Off.kept {F a b : BitVec 64} {sz n : Nat} {d d' : DataMem} (h : Off F a sz d b n)
    (hk : Kept d d') : Off F a sz d' b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

theorem apart_symm {a c : BitVec 64} {n k : Nat} (h : Apart a n c k) : Apart c k a n := by
  unfold Apart at *; omega

/-- **A part of a further region** is one. -/
theorem Off.sub {F a b : BitVec 64} {sz n o k : Nat} {d : DataMem} (h : Off F a sz d b n)
    (hk : o + k ≤ n) (hk0 : 0 < k) : Off F a sz d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, hF, hM⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm (o + i) (by omega)
  · unfold NoWrap; omega
  · unfold Apart at *; omega
  · unfold Apart at *; omega

/-- **The environment is well formed**: each further region `rs[i]` is `Off`; a writable one
(`i + 2 ∉ ro`) is apart from the others. -/
theorem lenv_wf {F a : BitVec 64} {sz : Nat} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hb : Base F a sz st.dmem)
    (hrs : ∀ e ∈ rs, Off F a sz st.dmem e.1 e.2)
    (hw : ∀ i (hi : i < rs.length), i + 2 ∉ ro →
      ∀ j (hj : j < rs.length), j ≠ i → Apart rs[i].1 rs[i].2 rs[j].1 rs[j].2) :
    (lenv F a sz st rs ro ret).WFRo := by
  have hget : ∀ r b n, (lenv F a sz st rs ro ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = frameBytes) ∨ (r = 1 ∧ b = a ∧ n = sz) ∨
        (∃ i, ∃ hi : i < rs.length, r = i + 2 ∧ rs[i] = (b, n)) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · simp only [List.getElem?_cons_succ] at h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
      exact .inr (.inr ⟨i, hi, rfl, e⟩)
  have hoff : ∀ i (hi : i < rs.length), Off F a sz st.dmem rs[i].1 rs[i].2 := fun i hi ↦
    hrs _ (List.getElem_mem hi)
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hwr hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frameNw
    · exact hb.selfNw
    · have := (hoff i hi).2.1; rw [he] at this; exact this
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frame
    · exact hb.self
    · have := (hoff i hi).1; rw [he] at this; exact this
  · have hro : r ∉ ro := hwr
    rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨j, hj, rfl, he'⟩
    · exact absurd rfl hne
    · exact hb.apart
    · have := (hoff j hj).2.2.1; rw [he'] at this; exact this
    · exact apart_symm hb.apart
    · exact absurd rfl hne
    · have := (hoff j hj).2.2.2; rw [he'] at this; exact this
    · have := (hoff i hi).2.2.1; rw [he] at this; exact apart_symm this
    · have := (hoff i hi).2.2.2; rw [he] at this; exact apart_symm this
    · have := hw i hi hro j hj (fun e ↦ hne (by rw [e])); rw [he, he'] at this; exact this

variable [Kraken.Labels] {F a : BitVec 64} {sz : Nat} {st : MachineData}
  {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}

omit [Kraken.Labels] in
/-- The base of region `r + 2`. -/
theorem lenv_base {r : Nat} {b : BitVec 64} {n : Nat} (hr : rs[r]? = some (b, n)) :
    (lenv F a sz st rs ro ret).base (r + 2) = b := by
  simp [Env.base, Env.ofMachine, hr]

omit [Kraken.Labels] in
theorem lenv_base1 : (lenv F a sz st rs ro ret).base 1 = a := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem lenv_base0 : (lenv F a sz st rs ro ret).base 0 = F := by simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem ofInt0 (b : BitVec 64) : b + BitVec.ofInt 64 0 = b := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' →
    AllOf P (l ++ l')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

/-- **`bodyS`'s state describes a body state**: RSP at the frame's offset `8`, R14 `self` (but with
`noSelf`); the further regions `rs` of sizes `ex`, the registers `k`, labels, bounds and aliases as
given; XMM0 to XMM3 their atoms. -/
theorem match_body {ex : List Nat} {k : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    {bd : List (Sym × Nat)} {lab : List (Label × Nat)} {noSelf : Bool} (hreg : RegionsOk ex rs)
    (hrsp : rspOf st = F + 8#64) (hr14 : noSelf = false → reg st .r14 = a)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (lenv F a sz st rs ro ret)) k)
    (hal : AllOf (fun p => p.1.eval (lenv F a sz st rs ro ret) =
      (lenv F a sz st rs ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hbd : AllOf (fun p => (p.1.eval (lenv F a sz st rs ro ret)).toNat < p.2) bd)
    (hlab : AllOf (fun p => (lenv F a sz st rs ro ret).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) lab) :
    Match (lenv F a sz st rs ro ret) (bodyS sz ro ex k al bd lab noSelf) st := by
  have hk' : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (lenv F a sz st rs ro ret))
      (k ++ (.rsp, .ptr 0 8) :: if noSelf then [] else [(.r14, .ptr 1 0)]) := by
    refine allOf_append hk ⟨?_, ?_⟩
    · show rspOf st = F + BitVec.ofInt 64 8
      rw [hrsp]; rfl
    · cases noSelf
      · refine ⟨?_, trivial⟩
        show reg st .r14 = a + BitVec.ofInt 64 0
        rw [ofInt0]; exact hr14 rfl
      · trivial
  exact (((match_ofMachine_ro (m := st) (regions := (F, frameBytes) :: (a, sz) :: rs)
    (vars := fun _ ↦ 0) (ret := ret) (ro := ro) (sregions := [frameBytes, sz] ++ ex)
    (known := k ++ (.rsp, .ptr 0 8) :: if noSelf then [] else [(.r14, .ptr 1 0)]) (labels := lab)
    (bounds := bd) (aliases := al)
    (by simp only [List.cons_append, List.nil_append, RegionsOk, true_and]; exact hreg)
    hk' hlab hbd hal).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
      |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)

/-! ## Leaves -/

/-- **A leaf whose state passes `ok`.** -/
theorem OkAt.of {env : Env} {s : Bool} {rsp : Int} {ks : List Reg64} {vr : List (RegMm × List Sym)}
    {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState} (hm : Match env S st)
    (h : ok s rsp ks vr rv mem S = true) : OkAt env s rsp ks vr rv mem S st := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨hm, hm.regs .rsp _ h1, fun hs ↦ ?_, fun r hr ↦ hm.regs r _ (h3 r hr),
    fun p hp ↦ hm.vregs p.1 _ (h4 p hp), fun p hp ↦ hm.regs p.1 _ (h5 p hp), h6⟩
  have := h2.resolve_left (by rw [hs]; decide)
  exact (hm.regs .r14 _ this).trans (ofInt0 _)

/-- A vector register kept as its atom keeps its lanes. -/
theorem lanes_of_xL {env : Env} {r : RegMm} {z : BitVec 512} (h : VecOk env (xL r) z) :
    ∀ j < 8, lane64 z j = lane64 (env.zmms r) j := by
  intro j hj
  rw [h j (by omega)]
  simp [vlaneAt, xL, mkLanes, hj, Sym.eval]

omit [Kraken.Labels] in
theorem vbyte_congr {z z' : BitVec 512} (h : ∀ j < 8, lane64 z' j = lane64 z j) {q : Nat}
    (hq : q < 16) : vbyte z' q = vbyte z q := by
  rw [vbyte, vbyte, h _ (by omega)]

omit [Kraken.Labels] in
/-- A property of the expected leaves is one of the leaves. -/
theorem allOf_of_chkL {P : Leaf → Prop} : ∀ {lv : List Leaf} {es : List Exp}, chkL lv es = true →
    AllOf (fun e ↦ ∀ S, e.ok S = true → P ⟨e.conds, S, e.stop⟩) es → AllOf P lv
  | [], [], _, _ => trivial
  | ⟨c, S, p⟩ :: lv, e :: es, h, hP => by
    simp only [chkL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1 h2
    exact ⟨hP.1 S h3, allOf_of_chkL h4 hP.2⟩
  | [], _ :: _, h, _ => by simp [chkL] at h
  | _ :: _, [], h, _ => by simp [chkL] at h

end

public section

theorem allOf_mono' {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    ∀ {l : List α}, AllOf P l → AllOf Q l
  | [], _ => trivial
  | _ :: _, hl => ⟨h _ hl.1, allOf_mono' h hl.2⟩

/-- **A walk whose leaves are the expected ones**, the continuation given for each. -/
theorem walk_exp [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)}
    {cuts : List Nat} {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {es : List Exp}
    (hw : chk (run code jt cuts i S) es = true) (hwf : env.WFRo)
    (hret : AllOf (fun e ↦ e.stop.RetOk env k) es) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match env S st'.data →
      CondsOk env e.conds → e.stop.Ok env k st' → Eventually (step1 Host.exe) R st') es) :
    Eventually (step1 Host.exe) R st := by
  unfold chk at hw
  split at hw
  · rename_i lv hlv
    refine walk_then hp hlv hwf (allOf_of_chkL hw ?_) hpc hm (allOf_of_chkL hw ?_)
    · exact allOf_mono' (fun e h _ _ ↦ h) hret
    · exact allOf_mono' (fun e h S hS st' ⟨h1, h2, h3⟩ ↦ h S hS st' h1 h2 h3) cont
  · cases hw

end

end ProverX64V3Clmul.Execute.Links
