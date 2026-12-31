module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Str.Contract
public import ProverAsm.Runtime.X64.Topology.Value
public import Elf.X64.Sym.Cfg.Cut

/-!
# Walks that write nothing

The string functions of `TOPOLOGY`'s setup call nothing and write at most their pushes. Between those, a walk's regions
are all read only: `roEnv` is its environment, `roCut` its state, `ro_walk` its leaves, each with the memory unchanged.
`Same` is what such a stretch keeps: the memory, RSP, the direction flag, the registers it does not write. `Eff.of_same`
is the function's effect.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The environment of a walk from `m` whose regions `rs` are all read only. -/
def roEnv (m : MachineData) (rs : List (BitVec 64 × Nat)) : Env :=
  { Env.ofMachine m rs (fun _ ↦ 0) 0 with roRegions := List.range rs.length }

/-- The state of such a walk: the regions' sizes, the known registers, the labels at regions' bases, the bounds, the
aliases, the vector registers. -/
def roCut (sz : List Nat) (regs : List (Reg64 × Sym)) (labs : List (Label × Nat) := [])
    (bds : List (Sym × Nat) := []) (als : List (Sym × Nat × Int) := []) (vr : List (RegMm × List Sym) := []) :
    SState :=
  { init sz regs labs bds als with vregs := vr, roRegions := List.range sz.length }

/-- A leaf that wrote nothing and is no call. -/
def quiet (lf : Leaf) : Bool := lf.S.mem.isEmpty && match lf.stop with
  | .call _ _ => false
  | .callAt _ _ => false
  | _ => true

/-- The leaf keeps RSP at region `0`'s base and the registers `rs`. -/
def keeps (rs : List Reg64) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && rs.all fun r ↦ S.reg r == some (.reg r)

/-- The stop is a cut of `is`. -/
def atOne (is : List Nat) : Stop → Bool
  | .at i => is.contains i
  | _ => false

/-- **What a stretch without writes keeps** from the entry `m0`: the memory `d`, RSP at `b`, the registers `rs`. -/
structure Same (b : BitVec 64) (rs : List Reg64) (d : DataMem) (m0 m : MachineData) : Prop where
  mem : m.dmem = d
  rsp : reg m .rsp = b
  regs : ∀ r ∈ rs, reg m r = reg m0 r
  df : m.df = m0.df

end

public section

/-! ## The walk -/

theorem regionsOk_sizes : ∀ rs : List (BitVec 64 × Nat), RegionsOk (rs.map (·.2)) rs
  | [] => trivial
  | _ :: rs => ⟨rfl, regionsOk_sizes rs⟩

theorem ro_wf {m : MachineData} {rs : List (BitVec 64 × Nat)}
    (h : ∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2) : (roEnv m rs).WFRo where
  noWrap r b n hb := (h (b, n) (List.mem_of_getElem? (show rs[r]? = some (b, n) from hb))).2
  mapped r b n hb := (h (b, n) (List.mem_of_getElem? (show rs[r]? = some (b, n) from hb))).1
  disjointOf r _ b _ n _ hr _ hb _ := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (show rs[r]? = some (b, n) from hb)
    exact absurd (List.mem_range.mpr hlt) hr

theorem ro_match [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {sz : List Nat}
    {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {bds : List (Sym × Nat)}
    {als : List (Sym × Nat × Int)} {vr : List (RegMm × List Sym)} (hsz : rs.map (·.2) = sz)
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (roEnv m rs)) regs)
    (hl : AllOf (fun p ↦ (roEnv m rs).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labs)
    (hb : AllOf (fun p ↦ (p.1.eval (roEnv m rs)).toNat < p.2) bds)
    (ha : AllOf (fun p ↦ p.1.eval (roEnv m rs) = (roEnv m rs).base p.2.1 + BitVec.ofInt 64 p.2.2) als)
    (hv : ∀ p ∈ vr, VecOk (roEnv m rs) p.2 (m.zmms.get512 p.1)) :
    Match (roEnv m rs) (roCut sz regs labs bds als vr) m := by
  subst hsz
  have e : roCut (rs.map (·.2)) regs labs bds als vr =
      { init (rs.map (·.2)) regs labs bds als with vregs := vr, roRegions := List.range rs.length } := by
    unfold roCut
    rw [List.length_map]
  rw [e]
  exact { match_ofMachine_ro (m := m) (regions := rs) (vars := fun _ ↦ 0) (ret := 0) (ro := List.range rs.length)
      (regionsOk_sizes rs) hr hl hb ha with
    vregs := fun r ls h ↦ hv (r, ls) (vlookup_mem h) }

/-- Every lane of a vector register as its atom. -/
theorem lanes_ok [Kraken.Labels] (env : Env) (r : RegMm) : VecOk env (mkLanes 8 (Sym.vreg r)) (env.zmms r) := by
  intro j hj
  have hj8 : j < 8 := by omega
  rw [vlaneAt_mkLanes]
  simp only [hj8, ↓reduceIte]
  rfl

/-- **The leaves of a walk that writes nothing**: each leaves the memory as it was. -/
theorem ro_walk [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv) {st : MachineState}
    {rs : List (BitVec 64 × Nat)} (hwf : ∀ r ∈ rs, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hm : Match (roEnv st.data rs) S st.data) (hpc : st.pc = Host.addrOf (k + i)) (hq : lv.all quiet = true)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Match (roEnv st.data rs) lf.S st'.data → CondsOk (roEnv st.data rs) lf.conds →
      lf.stop.Ok (roEnv st.data rs) k st' → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  refine walk_cases hp hw (ro_wf hwf) (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨h1, h2, h3⟩ ↦
    mem_of_allOf cont hlf st' h1 h2 h3 (h1.dmem_eq_ro (ro_wf hwf) ?_)
  · have := List.all_eq_true.mp hq lf hlf
    obtain ⟨c, s, stop⟩ := lf
    cases stop <;> first
      | exact trivial
      | simp [quiet] at this
  · have := List.all_eq_true.mp hq lf hlf
    simp only [quiet, Bool.and_eq_true] at this
    exact List.isEmpty_iff.mp this.1

/-- A register's value at a leaf. -/
theorem regV [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (r : Reg64) (v : Sym)
    (h : S.reg r = some v := by decide +kernel) : reg m r = v.eval env := hm.regs r v h

/-- A leaf's condition has the value that the leaf says. -/
theorem cond_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} {c : SBool} {v : Bool} (hc : CondsOk env cs)
    (h : (c, v) ∈ cs) : c.eval env = v :=
  mem_of_allOf (P := fun p : SBool × Bool ↦ p.1.eval env = p.2) (a := (c, v)) hc h

/-- A walk that writes none of the callee-saved registers. -/
theorem regs_saved [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h : ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ S.reg r == some (.reg r)) = true := by decide +kernel)
    (r : Reg64) (hr : calleeSaved r = true) : m.regs.get64 r = env.regs r :=
  hm.regs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp h r (by
    cases r <;> first
      | (cases hr; done)
      | simp)))

/-- A register that a leaf leaves alone. -/
theorem regK [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (r : Reg64)
    (h : S.reg r = some (.reg r) := by decide +kernel) : reg m r = env.regs r := hm.regs r _ h

/-- A vector register's lane, as a leaf has it. -/
theorem lane_of [Kraken.Labels] {env : Env} {S1 : SState} {m : MachineData} (hm : Match env S1 m)
    {r : RegMm} {j : Nat} {v : Sym}
    (hj : j < 8) (h : (vlookup r S1.vregs).map (fun ls ↦ vlaneAt ls j) = some v) :
    lane64 (m.zmms.get512 r) j = v.eval env := by
  obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hm.vregs r ls h1 j (show 64 * j < 512 by omega)

theorem atOne_iff {is : List Nat} {s : Stop} (h : atOne is s = true) : ∃ i ∈ is, s = .at i := by
  cases s <;> first
    | (simp [atOne] at h; done)
    | exact ⟨_, List.contains_iff_mem.mp h, rfl⟩

/-- `ro_walk` where every leaf is as the test `P` says. -/
theorem ro_walk_all [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (P : Leaf → Bool) (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv)
    {st : MachineState} {rs : List (BitVec 64 × Nat)} (hwf : ∀ r ∈ rs, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2)
    (hm : Match (roEnv st.data rs) S st.data) (hpc : st.pc = Host.addrOf (k + i)) (hq : lv.all quiet = true)
    (hP : lv.all P = true) {R : MachineState → Prop}
    (cont : ∀ lf, P lf = true → ∀ st', Match (roEnv st.data rs) lf.S st'.data → CondsOk (roEnv st.data rs) lf.conds →
      lf.stop.Ok (roEnv st.data rs) k st' → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  ro_walk hp hw hwf hm hpc hq (allOf_of_forall fun lf hlf st' h1 h2 h3 h4 ↦
    cont lf (List.all_eq_true.mp hP lf hlf) st' h1 h2 h3 h4)

/-! ## What the stretch keeps -/

section
variable {b : BitVec 64} {rs : List Reg64} {d : DataMem} {m0 m m' : MachineData}

/-- RSP as a walk's state has it. -/
theorem Same.rsp0 [Kraken.Labels] (h : Same b rs d m0 m) {n : Nat} {Rs : List (BitVec 64 × Nat)} :
    m.regs.get64 .rsp = (Sym.ptr 0 0).eval (roEnv m ((b, n) :: Rs)) :=
  h.rsp.trans (BitVec.add_zero b).symm

theorem Same.step [Kraken.Labels] (h : Same b rs d m0 m) {n : Nat} {Rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (roEnv m ((b, n) :: Rs)) S m') (hd : m'.dmem = m.dmem) (hk : keeps rs S = true := by decide +kernel) :
    Same b rs d m0 m' := by
  simp only [keeps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  exact ⟨hd.trans h.mem, (hm.regs .rsp _ hk.1).trans (BitVec.add_zero b),
    fun r hr ↦ (hm.regs r _ (hk.2 r hr)).trans (h.regs r hr), hm.df.trans h.df⟩

end

/-- A call that takes nothing, writes nothing but its stack and leaves the runtime alone. -/
theorem Eff.of_scratch [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (h : CallOk rt S σ [] m) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (scratch m S))
    (hr : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hd : m'.df = false) :
    Eff rt S σ σ NoG [] [] m m' := by
  have h0 : ∀ p : BitVec 64, ¬ InRange (0#64) 0 p := fun _ h ↦ Nat.not_lt_zero _ h
  have ho : OutOk σ S m 0#64 0 :=
    ⟨⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩,
      fun _ _ _ _ ↦ h0 _⟩
  have hl : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  exact ((Body.start (W := fun p ↦ scratch m S p ∨ InRange (0#64) 0 p) h.1.1 hl).write
    (WrOk.of h ho fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hk hs fun p hp ↦ .inl (.inl hp)).eff hl
    (List.Perm.refl _) (fun p hp ↦ hp.imp id fun hp ↦ absurd hp (h0 p)) hr hd

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem ev_and : (Sym.bin .and .W64 a b).eval env = a.eval env &&& b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A 64-bit equality that holds. -/
theorem of_eq (h : (SBool.cmp .eq .W64 a b).eval env = true) : a.eval env = b.eval env :=
  of_decide_eq_true (eq64.symm.trans h)

theorem of_ne (h : (SBool.cmp .eq .W64 a b).eval env = false) : a.eval env ≠ b.eval env :=
  of_decide_eq_false (eq64.symm.trans h)

theorem of_not_t {c : SBool} (h : (SBool.not c).eval env = true) : c.eval env = false := by
  simpa only [SBool.eval, Bool.not_eq_true'] using h

theorem of_not_f {c : SBool} (h : (SBool.not c).eval env = false) : c.eval env = true := by
  simpa only [SBool.eval, Bool.not_eq_false'] using h

/-- `b < a`, as `ja` after `cmp` has it. -/
theorem above64 : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env =
    decide ((b.eval env).toNat < (a.eval env).toNat) := by
  rw [show (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env =
    (!(SBool.cmp .ult .W64 a b).eval env && !(SBool.cmp .eq .W64 a b).eval env) from rfl, ult64, eq64,
    Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← BitVec.toNat_inj]
  omega

/-- `a ≤ b`, as `jbe` after `cmp` has it. -/
theorem of_ule (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = true) :
    (a.eval env).toNat ≤ (b.eval env).toNat := by
  rw [show (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
    ((SBool.cmp .ult .W64 a b).eval env || (SBool.cmp .eq .W64 a b).eval env) from rfl, ult64, eq64,
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq (congrArg BitVec.toNat h)

omit [Kraken.Labels] in
/-- A byte of the environment's memory. -/
theorem load1 (env : Env) (r off : Nat) : env.load r off 1 =
    BitVec.ofNat 64 ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  have h := natOfBytes_append_single [] ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0)
  simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.one_mul] at h
  unfold Env.load
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, ofBytes_natCast, h, BitVec.ofInt_natCast]
  simp [Nat.ofBytes]

end

/-- A word is its number. -/
theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The function's return**: the word at RSP. -/
theorem ret_pc {m0 m : MachineData} {b : BitVec 64} {n o : Nat} {Rs : List (BitVec 64 × Nat)} [Kraken.Labels]
    {st : MachineState} (h : WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (retOf m0).toBitVec.toNat)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 o 8).eval (roEnv m ((b, n) :: Rs)))) : st.pc = retOf m0 := by
  rw [hpc, show (Sym.load 0 o 8).eval (roEnv m ((b, n) :: Rs)) = _ from load_word rfl h, ofNat_self]
  exact Int64.ofBitVec_toBitVec _

/-- The return address's word at the entry. -/
theorem ret_word {m : MachineData} {S : Nat} (h : StackOk m S) :
    Mapped m.dmem (rspOf m) 8 ∧ WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  have hm : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ by
    have h1 := h.1
    have h2 := h.2.1
    refine stackOk_mapped h ((scratchRet_iff h1 h2).mpr ?_)
    rw [toNat_add_of_lt (by omega)]
    omega
  exact ⟨hm, wordAt_ret hm⟩

/-- Part of the caller's bytes. -/
theorem part {d : DataMem} {p x : BitVec 64} {n w : Nat} (h : Mapped d p n ∧ NoWrap p n) (hw : 0 < w)
    (hx : x.toNat + w ≤ n) : Mapped d (p + x) w ∧ NoWrap (p + x) w := by
  have := h.1.shift hx
  have h' := h.2.shift hx hw
  rw [ofNat_self] at this h'
  exact ⟨this, h'⟩

end

end ProverAsm.Runtime.Topo
