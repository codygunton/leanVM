module

public import ProverAsm.Runtime.X64.Topology.PathFwd.Comps
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The start of `_starts_with` and `_strip_prefix`

Both functions take two paths, `RSI` bytes at RDI and `RCX` bytes at RDX, compute each one's root flag, and build its
`Components`. They differ in offsets and in the register `r1` of the first flag, so the walks' leaves are checked
(`entChk`, `beginChk`) against one description.

- `entry`: to the state `At25`, for a path that is empty or not (`a`, `b`).
- `Two.begin`: the two iterators, at their paths' starts.
-/

namespace ProverAsm.Runtime.Topo.PathFwd

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack hiding NextPre NextG

@[expose] public section

/-- The entry's facts: two paths of the caller's and `bcmp`'s GOT slot. -/
structure TwoPre [Kraken.Labels] (S : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : CallRule m
  p : Off S m (reg m .rdi) (reg m .rsi).toNat
  q : Off S m (reg m .rdx) (reg m .rcx).toNat
  slot : Off S m (gotAddr "bcmp") 8
  got : WordAt m.dmem (gotAddr "bcmp") 8 (Kraken.label! "bcmp").toBitVec.toNat

/-- The windows of the entry's walk: a byte of each path that is not empty. -/
def entW (a b : Bool) : List Nat := (if a then [1] else []) ++ (if b then [1] else [])

/-- The entry's registers. -/
def entR (f : Nat) (a b : Bool) : List (Reg64 × Sym) :=
  (.rsp, .ptr 0 (f : Int)) :: ((if a then [] else [(.rsi, .lit 0)]) ++ (if b then [] else [(.rcx, .lit 0)]))

/-- The entry's aliases. -/
def entA (a b : Bool) : List (Sym × Nat × Int) :=
  (if a then [(.reg .rdi, 1, 0)] else []) ++ (if b then [(.reg .rdx, if a then 2 else 1, 0)] else [])

/-- The windows' addresses. -/
def entRs (m0 : MachineData) (a b : Bool) : List (BitVec 64 × Nat) :=
  (if a then [(reg m0 .rdi, 1)] else []) ++ (if b then [(reg m0 .rdx, 1)] else [])

/-- A root flag in `r`: `0`, or whether the window `w`'s byte is `/`. -/
def flagChk (L : SState) (r : Reg64) (w : Nat) (on : Bool) : Bool :=
  L.reg r == some (.lit 0) || on && L.reg r ==
    some (.bin .merge .W8 (.reg r) (.ite (.cmp .eq .W8 (.load w 0 1) (.lit 47)) (.lit 1) (.lit 0)))

/-- A leaf of the entry's walk. -/
def entChk (f : Nat) (rs : List (Nat × Reg64)) (r1 : Reg64) (a b : Bool) (lf : Leaf) : Bool :=
  (match lf.stop with | .at i => i == 25 | _ => false) && savesOk lf.S rs && rgChk lf.S [(.rsp, 8), (.rbp, f - 8)] &&
    lf.S.reg .rdi == some (.reg .rdi) && lf.S.reg .rdx == some (.reg .rdx) &&
    lf.S.reg .rsi == some (if a then .reg .rsi else .lit 0) &&
    lf.S.reg .rcx == some (if b then .reg .rcx else .lit 0) &&
    flagChk lf.S r1 1 a && flagChk lf.S .rax (if a then 2 else 1) b

/-- **The state at directive 25**: the arguments, and the root flags in `r1` and AL. -/
structure At25 (f : Nat) (r1 : Reg64) (m0 m : MachineData) : Prop where
  rg : Rg f m0 m [(.rsp, 8), (.rbp, f - 8)]
  rdi : reg m .rdi = reg m0 .rdi
  rsi : reg m .rsi = reg m0 .rsi
  rdx : reg m .rdx = reg m0 .rdx
  rcx : reg m .rcx = reg m0 .rcx
  h1 : ∃ h, (reg m r1).toNat % 2 ^ 8 = h ∧ Pos m0.dmem (reg m0 .rdi) (reg m0 .rsi).toNat 0 1 h
  h2 : ∃ h, (reg m .rax).toNat % 2 ^ 8 = h ∧ Pos m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat 0 1 h

/-- A leaf stores a register's word at `o`. -/
def wordChk (L : SState) (o : Nat) (r : Reg64) : Bool :=
  (List.range 8).all fun i ↦ findWrite 0 (o + i) L.mem == some (.reg r, i)

/-- A leaf stores the byte `v`, merged into some register, at `o`. -/
def byteChk (L : SState) (o v : Nat) : Bool := match findWrite 0 o L.mem with
  | some (.un .trunc .W8 (.bin .merge .W8 _ (.lit c)), 0) => c == v
  | _ => false

/-- **A leaf that builds the two iterators** at `c` and `c'`. -/
def beginChk (L : SState) (c c' : Nat) (r1 : Reg64) : Bool :=
  wordChk L c .rdi && wordChk L (c + 8) .rsi && byteChk L (c + 56) 1 && byteChk L (c + 57) 2 &&
    findWrite 0 (c + 58) L.mem == some (.un .trunc .W8 (.reg r1), 0) && byteChk L (c + 16) 255 && wordChk L c' .rdx &&
    wordChk L (c' + 8) .rcx && findWrite 0 (c' + 56) L.mem == some (.lit 513, 0) &&
    findWrite 0 (c' + 57) L.mem == some (.lit 513, 1) &&
    findWrite 0 (c' + 58) L.mem == some (.un .trunc .W8 (.reg .rax), 0)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}

/-- The entry's facts, from the exported contracts' precondition. -/
theorem TwoPre.of (h : TwoPaths rt S σ m) : TwoPre S m := by
  obtain ⟨⟨⟨⟨h1, -, -, -, h2, h3⟩, h4, -⟩, -, -⟩, hp, hq⟩ := h
  have hb : "bcmp" ∈ runtimeSyms := by decide
  obtain ⟨w1, w2, -⟩ := h2.1 _ hb
  exact ⟨h1, (by call_rule h4), ⟨hp.1, hp.2.1, fun i hi ↦ (hp.2.2 i hi).2⟩, ⟨hq.1, hq.2.1, fun i hi ↦ (hq.2.2 i hi).2⟩,
    ⟨w1.1, w2, h3 _ hb⟩, w1⟩

/-- The runtime's side of a function that writes nothing for its caller. -/
theorem eff_noG (h : TwoPaths rt S σ m) (e : MemEff S NoG m m') : Eff rt S σ σ NoG [] [] m m' :=
  e.eff h.1 (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h

end

section
variable [Kraken.Labels] {E : Env} {L : SState} {f c c' o v : Nat} {m0 m m1 : MachineData} {r r1 : Reg64}

/-- A root flag at a leaf. -/
theorem flag_at {regs : List (BitVec 64 × Nat)} {w sz : Nat} {on : Bool} {p : BitVec 64} {n : Nat}
    (hE : EnvOf E m0 regs) (hm : Match E L m1) (hc : flagChk L r w on = true)
    (hw : on = true → 0 < n ∧ regs[w]? = some (p, sz) ∧ (m0.dmem.get? p).isSome) :
    ∃ h, (reg m1 r).toNat % 2 ^ 8 = h ∧ Pos m0.dmem p n 0 1 h := by
  simp only [flagChk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with hc | ⟨hon, hc⟩
  · exact root_zero (hm.regs _ _ hc)
  · obtain ⟨hn, h1, h2⟩ := hw hon
    refine root_val hn ?_ (hm.regs _ _ hc)
    rw [hE.byte h1 (by rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]; exact h2)]
    exact Nat.mod_eq_of_lt (bt_lt _ _)

/-- A register's word that a walk stores. -/
theorem fw_reg (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : o + 8 ≤ f + 8)
    (hc : wordChk L o r = true) :
    Fw f m0 m1 o 8 (reg m r).toNat :=
  put hm (hE.at_ (r := 0) rfl) ho (x := .reg r)
    (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))) (congrArg BitVec.toNat (hE.reg r))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

/-- The low byte of a register that a walk stores. -/
theorem fw_low (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : o < f + 8)
    (hc : findWrite 0 o L.mem = some (.un .trunc .W8 (.reg r), 0)) : Fw f m0 m1 o 1 ((reg m r).toNat % 2 ^ 8) := by
  refine put hm (hE.at_ (r := 0) rfl) ho (x := .un .trunc .W8 (.reg r)) (fun i hi ↦ ?_)
    (trunc_lo.trans (congrArg (·.toNat % 2 ^ 8) (hE.reg r))) (Nat.mod_lt _ (by decide))
  obtain rfl : i = 0 := by omega
  exact hc

/-- A byte merged into a register that a walk stores. -/
theorem fw_byte (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1) (ho : o < f + 8) (hv : v < 2 ^ 8)
    (hc : byteChk L o v = true) : Fw f m0 m1 o 1 v := by
  unfold byteChk at hc
  split at hc
  · rename_i x d h1
    obtain rfl := beq_iff_eq.mp hc
    refine put hm (hE.at_ (r := 0) rfl) ho (x := .un .trunc .W8 (.bin .merge .W8 x (.lit d))) (fun i hi ↦ ?_)
      (trunc_lo.trans (lo_merge.trans (lit_lo hv))) hv
    obtain rfl : i = 0 := by omega
    exact h1
  · exact absurd hc (by decide)

/-- **The two iterators, built.** -/
theorem Two.begin (h : At25 f r1 m0 m) (hE : EnvOf E m (regsOf f m0 [] [])) (hm : Match E L m1)
    (ho : c + 59 ≤ f ∧ c' + 59 ≤ f) (hc : beginChk L c c' r1 = true) : ∃ h1 h2, Two f c c' m0 m1 (reg m0 .rdi)
      (reg m0 .rsi).toNat (reg m0 .rdx) (reg m0 .rcx).toNat 0 1 h1 0 1 h2 ∧ (reg m r1).toNat % 2 ^ 8 = h1 := by
  simp only [beginChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := hc
  obtain ⟨h1, e1, p1⟩ := h.h1
  obtain ⟨h2, e2, p2⟩ := h.h2
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have w1 := fw_reg hE hm (by omega) c1
  have w2 := fw_reg hE hm (by omega) c2
  have w5 := fw_low hE hm (by omega) c5
  have w7 := fw_reg hE hm (by omega) c7
  have w8 := fw_reg hE hm (by omega) c8
  have w11 := fw_low hE hm (by omega) c11
  rw [h.rdi] at w1
  rw [h.rsi] at w2
  rw [h.rdx] at w7
  rw [h.rcx] at w8
  rw [e1] at w5
  rw [e2] at w11
  exact ⟨h1, h2, ⟨⟨by rw [z]; exact w1, w2, fw_byte hE hm (by omega) (by decide) c3,
    fw_byte hE hm (by omega) (by decide) c4, w5⟩,
    ⟨by rw [z]; exact w7, w8,
      put1 hm (hE.at_ (r := 0) rfl) (by omega) c9 (show (byteOf (BitVec.ofNat 64 513) 0).toNat = 1 by decide),
      put1 hm (hE.at_ (r := 0) rfl) (by omega) c10 (show (byteOf (BitVec.ofNat 64 513) 1).toNat = 2 by decide), w11⟩,
    p1, p2, fw_byte hE hm (by omega) (by decide) c6⟩, e1⟩

end

section
variable [Host] {S f lo k : Nat} {rs : List (Nat × Reg64)} {m0 : MachineData} {r1 : Reg64}

/-- **The entry's walk**, for paths that are empty or not as `a` and `b` say. -/
theorem entry_walk {code : List Directive} {jt : List (Nat × Nat)} (hp : NativeRustcX64.Placed code k) (F : Fn S f f NoG [] m0)
    (h : TwoPre S m0) {l : Int64} (hk : l = Host.addrOf k) (hoff : ∀ q ∈ rs, q.1 + 8 ≤ f) (a b : Bool)
    (ha : if a then 0 < (reg m0 .rsi).toNat else reg m0 .rsi = 0#64)
    (hb : if b then 0 < (reg m0 .rcx).toNat else reg m0 .rcx = 0#64) {lv : List Leaf}
    (hw : run code jt [25] 0 (cutS ((f + 8) :: entW a b) (List.range' 1 (entW a b).length) (entR f a b) (entA a b) []) =
      some lv) (hchk : lv.all (leafOk 0 [(0, 0, f)] []) = true) (hl : lv.all (entChk f rs r1 a b) = true)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + 25) → In S f NoG rs [] m0 st'.data → At25 f r1 m0 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R ⟨m0, l⟩ := by
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have op : ∀ {p : BitVec 64} {n : Nat}, Off S m0 p n → 0 < n → Off S m0 p 1 ∧ (m0.dmem.get? p).isSome := fun ho hn ↦ by
    have h1 := ho.part (o := 0) (k := 1) (by omega) (by decide)
    have h2 := ho.1 0 hn
    rw [z] at h1 h2
    exact ⟨h1, h2⟩
  refine In.walk hp F (st := ⟨m0, l⟩) (.start F h.df.df) [] (entRs m0 a b) (fun r hr ↦ ?_) .nil (fun _ h ↦ nomatch h) hw
      0 [] hchk ?_ ?_ hk
    (fun E hE ↦
      ⟨((hE.ptr (r := 0) (o := f) rfl rfl).trans fr_top).symm, ?_⟩) (fun E hE ↦ ?_) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st' hE hh hI _ ↦ ?_
  · replace hr : r ∈ entRs m0 a b := hr
    unfold entRs at hr
    rcases List.mem_append.mp hr with hr | hr
    · cases a with
      | false => exact absurd hr List.not_mem_nil
      | true =>
        obtain rfl : r = (reg m0 .rdi, 1) := List.mem_singleton.mp hr
        exact ⟨(op h.p ha).1, Nat.succ_pos _⟩
    · cases b with
      | false => exact absurd hr List.not_mem_nil
      | true =>
        obtain rfl : r = (reg m0 .rdx, 1) := List.mem_singleton.mp hr
        exact ⟨(op h.q hb).1, Nat.succ_pos _⟩
  · cases a <;> cases b <;> simp [entW, entRs, RegionsOk]
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> simp only [AllOf, List.append_nil, List.nil_append, ite_true] <;>
      first | exact ⟨ha, trivial⟩ | exact ⟨hb, trivial⟩ | exact ⟨ha, hb, trivial⟩
  · cases a <;> cases b
    · exact trivial
    · exact ⟨alias_at hE (r := 1) rfl (hE.regv .rdx), trivial⟩
    · exact ⟨alias_at hE (r := 1) rfl (hE.regv .rdi), trivial⟩
    · exact ⟨alias_at hE (r := 1) rfl (hE.regv .rdi),
        alias_at hE (r := 2) rfl (hE.regv .rdx), trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hc := List.all_eq_true.mp hl lf hlf
  obtain ⟨cs, L, sp⟩ := lf
  simp only [entChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  have c1' : sp = .at 25 := by
    cases sp <;> first | exact congrArg _ (beq_iff_eq.mp c1) | exact absurd c1 Bool.false_ne_true
  subst c1'
  have rg : Rg f m0 st'.data [(.rsp, 8), (.rbp, f - 8)] := by
    simp only [rgChk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at c3
    exact ⟨(hm.regs _ _ c3.1).trans (hE.ptr (r := 0) rfl rfl), (hm.regs _ _ c3.2).trans (hE.ptr (r := 0) rfl rfl),
        trivial⟩
  refine cont st' hpc (hI.save (saves_written hE hm c2 hoff))
    ⟨rg, hE.keepR hm c4, ?_, hE.keepR hm c5, ?_, flag_at hE hm c8 (sz := 1) fun hon ↦ ?_,
      flag_at hE hm c9 (sz := 1) fun hon ↦ ?_⟩
  · cases a with
    | true => exact hE.keepR hm c6
    | false => exact (hm.regs _ _ c6).trans (Eq.symm ha)
  · cases b with
    | true => exact hE.keepR hm c7
    | false => exact (hm.regs _ _ c7).trans (Eq.symm hb)
  · subst hon
    exact ⟨ha, rfl, (op h.p ha).2⟩
  · subst hon
    exact ⟨hb, by cases a <;> rfl, (op h.q hb).2⟩

end

end

end ProverAsm.Runtime.Topo.PathFwd
