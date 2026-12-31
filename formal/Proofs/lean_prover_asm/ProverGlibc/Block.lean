module

public import ProverGlibc.Scalar
public import NativeRustcX64.Mem.Common
import ProverAsm.Heavy

/-!
# What the proofs of glibc's memory functions share

- `Call m F`: the entry state `m` of a call that asks for the copy or the fill `F`; `Returned m F st`: the function has returned with all of `F` done.
- `Track m m'`: RAX is the destination, RSP and the callee-saved registers are the entry's.
- `Word m l n v`: a tuning word of glibc at the label `l`.
- `At F m k i ρ V C st`: **the state in a block**: the machine is at the directive `i`; the registers that the block uses have the roles `ρ`, the vector registers hold `V`, and the offsets
  `C` are done. `At.ops` runs vector moves, `At.walk` a stretch without them, `At.branch` one that ends in a two-way branch, `At.sload` and `At.sstore` one scalar move, `At.movsb`
  `rep movsb`; `At.done` and `At.done1` are the returns.
- `role` closes an equation between a register's new value and its role; `offs` the conditions of a run of moves.
-/

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem

@[expose] public section

/-- A call that asks for `F`, at its entry. -/
structure Call (m : MachineData) (F : Frame) : Prop where
  stk : StackOk m 0
  ok : F.Ok
  d0 : F.d0 = m.dmem
  apart : Apart F.D F.n (rspOf m) 8
  df : m.df = false

/-- The function has returned with `F` done. -/
def Returned (m : MachineData) (F : Frame) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ reg st.data .rax = reg m .rdi ∧ (∀ i < F.n, st.data.dmem.get? (F.D + BitVec.ofNat 64 i) = some (F.byte (F.D + BitVec.ofNat 64 i))) ∧
    SameOutside m.dmem st.data.dmem (InRange F.D F.n) ∧ Saved m st.data ∧ st.data.df = m.df

/-- What holds from the first instruction on. -/
structure Track (m m' : MachineData) : Prop where
  rax : m'.regs.get64 .rax = reg m .rdi
  rsp : m'.regs.get64 .rsp = rspOf m
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  df : m'.df = m.df

/-- A symbolic state that keeps these registers. -/
def keepsT (S : SState) : Bool :=
  allRegs.all fun r ↦ !(calleeSaved r || r == .rax || r == .rsp) || S.reg r == some (.reg r)

section
variable [Kraken.Labels]

/-- A tuning word: mapped, and its value. -/
structure Word (m : MachineData) (l : Label) (n v : Nat) : Prop where
  mapped : Mapped m.dmem (Kraken.Labels.label! l).toBitVec n
  noWrap : NoWrap (Kraken.Labels.label! l).toBitVec n
  val : Mem.loadInt m.dmem (Kraken.Labels.label! l).toBitVec n = some (v : Int)

end

structure At [Host] (F : Frame) (m : MachineData) (k i : Nat) (ρ : Roles) (V : OHeld) (C : Int → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  tr : Track m st.data
  roles : ρ.Ok F st.data.regs.get64
  inv : OInv F V C st.data

/-- `vzeroupper; ret`. -/
def vzRet : List Directive := [.instr (.avx .W64 .W128 .vzeroupper), .instr (.regular .W64 .W64 .ret)]

/-- The symbolic state after a return. -/
def sEnd : SState := init [8] [(.rsp, .ptr 0 8)]

end

public section

variable {m : MachineData} {F : Frame}

theorem Track.sameRegs {m1 m2 : MachineData} (h : Track m m1) (hs : SameRegs m1 m2) : Track m m2 := by
  obtain ⟨h1, -, h3⟩ := hs
  exact ⟨by rw [h1]; exact h.rax, by rw [h1]; exact h.rsp, fun r hr ↦ by rw [h1]; exact h.saved r hr, h3.trans h.df⟩

theorem Track.walk [Kraken.Labels] {env : Env} {S : SState} {m1 m2 : MachineData} (h : Track m m1) (hr : env.regs = m1.regs.get64) (hm : Match env S m2) (hk : keepsT S = true)
    (hdf : m2.df = m1.df) : Track m m2 := by
  have hk' : ∀ r, (calleeSaved r || r == .rax || r == .rsp) = true → m2.regs.get64 r = m1.regs.get64 r := fun r hr' ↦ by
    have := List.all_eq_true.mp hk r (mem_allRegs r)
    rw [hr'] at this
    have := hm.regs r _ (by simpa using this)
    rw [this, ← hr]
    rfl
  exact ⟨(hk' _ rfl).trans h.rax, (hk' _ rfl).trans h.rsp, fun r hr' ↦ (hk' r (by rw [hr']; rfl)).trans (h.saved r hr'), hdf.trans h.df⟩

/-- The return block, with `vzeroupper` or without. -/
theorem ret_all [Host] {code : List Directive} {k i : Nat} {ds : List Directive} (hp : Placed code k) (hds : (code.drop i).take ds.length = ds) (hne : ds ≠ []) {S' : SState}
    (hx : exec ds sRet = some (S', .ret (.load 0 0 8))) (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.reg .rax)) (hmem : S'.mem = [])
    (hkeeps : keeps sRet S' = true) (he : Call m F) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (ht : Track m st.data) {V : OHeld} {C : Int → Prop}
    (hI : OInv F V C st.data) (hC : ∀ j : Int, 0 ≤ j → j < F.n → C j) : Eventually (step1 Host.exe) (Returned m F) st := by
  have hin : ds.IsInfixAt Host.prog (k + i) := by
    have : ds.IsInfixAt code i := by rw [← hds]; exact List.take_prefix _ _
    exact this.trans hp.1 hne
  have hD := he.ok.wrapD
  have hap := he.apart
  have hstk := he.stk
  have hsame : SameOutside m.dmem st.data.dmem (InRange F.D F.n) := fun p hp ↦ he.d0 ▸ hI.inv.same p fun ⟨j, hj, e⟩ ↦ hp (by
    have hb := hI.bound j hj
    have h1 := toNat_ofInt_add (A := F.D) he.ok.wrapD hb.1 hb.2
    unfold InRange
    rw [e]
    change ((F.D + BitVec.ofInt 64 j - F.D).toNat) < F.n
    rw [toNat_sub_of_le _ _ (by omega)]
    omega)
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ hsame _ (by
    unfold Apart at hap
    rw [inRange_iff hD, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]
    omega)
  have hmap : Mapped st.data.dmem (rspOf m) 8 := fun i hi ↦ by
    rw [hslot i hi]
    have := hstk.2.2 i (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _] at this
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hstk.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨show st.data.regs.get64 .rsp = (Sym.ptr 0 0).eval env by simp [Sym.eval, env, ht.rsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at hin hx hwf (fun _ h => nomatch h) hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' := hm'.dmem_eq hwf hmem
  have hs' := Match.saved hm hm' hwf rfl hkeeps
  refine ⟨?_, ?_, (Match.reg_eq hm hm' rfl hrax).trans ht.rax, ?_, ?_, ⟨fun r hr ↦ (hs'.1 r hr).trans (ht.saved r hr), ?_⟩, hm'.df.trans ht.df⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb] at hread
    rw [loadInt_congr hslot] at hread
    exact (retOf_of_loadInt hread).symm
  · have h := hm'.regs .rsp _ hrsp
    simp only [Sym.eval, env, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h
    exact h
  · intro i hi
    rw [hd']
    exact hI.inv.done _ ⟨i, hC i (by omega) (by omega), by rw [BitVec.ofInt_natCast]⟩
  · intro p hp
    rw [hd']
    exact hsame p hp
  · intro p hp
    rw [hd']
    exact hI.inv.kept p (he.d0 ▸ hp)

/-- **The return after `vzeroupper`**, with all done. -/
theorem finish [Host] {code : List Directive} {k i : Nat} (hp : Placed code k) (hi : (code.drop i).take 2 = vzRet) (he : Call m F) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (ht : Track m st.data) {V : OHeld} {C : Int → Prop} (hI : OInv F V C st.data) (hC : ∀ j : Int, 0 ≤ j → j < F.n → C j) : Eventually (step1 Host.exe) (Returned m F) st :=
  ret_all (ds := vzRet) (S' := sEnd) hp hi (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide) he hpc ht hI hC

/-! ## Walks -/

section
variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} {cuts : List Nat}

/-- **A walk that reads no memory**, with what it keeps. -/
theorem walk0 (hp : Placed code k) {i : Nat} {lv : List Leaf} (hw : run code jt cuts i gprInit = some lv) (hq : lv.all (fun lf ↦ quiet lf.S) = true) {st : MachineState}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (Env.ofMachine st.data []) k) lv) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (Env.ofMachine st.data []) k st' → Quiet st.data st'.data → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  gpr_then hp hw hq (Env.wf_nil _).toWFRo hret hpc (match_nil _) rfl rfl rfl rfl cont

/-- The environment of a walk that reads the word `l` of `n` bytes. -/
@[expose] def wordEnv (m : MachineData) (l : Label) (n : Nat) : Env := { Env.ofMachine m [((Kraken.Labels.label! l).toBitVec, n)] with roRegions := [0] }

/-- **A walk that reads one tuning word.** -/
theorem walk1 (hp : Placed code k) {i n v : Nat} {l : Label} {lv : List Leaf} (hw : run code jt cuts i (gprInit [n] [(l, 0)]) = some lv) (hq : lv.all (fun lf ↦ quiet lf.S) = true)
    {st : MachineState} (hword : Word st.data l n v) (hret : AllOf (fun lf ↦ lf.stop.RetOk (wordEnv st.data l n) k) lv) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wordEnv st.data l n) k st' → Quiet st.data st'.data → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hwf : (wordEnv st.data l n).WFRo :=
    { noWrap := fun r b n' h ↦ by
        match r, h with
        | 0, h => cases h; exact hword.noWrap
      mapped := fun r b n' h ↦ by
        match r, h with
        | 0, h => cases h; exact hword.mapped
      disjointOf := fun r r' b b' n1 n2 hr _ h _ ↦ by
        match r, h with
        | 0, h => exact absurd (List.mem_singleton.mpr rfl) hr }
  exact gpr_then hp hw hq hwf hret hpc
    (match_ofMachine_ro (m := st.data) (regions := [((Kraken.Labels.label! l).toBitVec, n)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [0]) (sregions := [n]) (known := [])
      (labels := [(l, 0)]) (bounds := []) (aliases := []) ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial) rfl rfl rfl rfl cont

/-- The word's value, as a walk reads it. -/
theorem word_eval {m : MachineData} {l : Label} {n v : Nat} (h : Word m l n v) : (Sym.load 0 0 n).eval (wordEnv m l n) = BitVec.ofNat 64 v := by
  let f := fun i ↦ (m.dmem.get? ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 i)).getD 0
  have h1 := loadInt_of_get? m.dmem (Kraken.Labels.label! l).toBitVec n f fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.mapped i hi)
    show _ = some ((m.dmem.get? _).getD 0)
    rw [hb]; rfl
  rw [h.val] at h1
  show BitVec.ofInt 64 (Int.ofBytes ((List.range n).map fun i ↦ (m.dmem.get? ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 (0 + i))).getD 0)) = _
  simp only [Nat.zero_add]
  rw [← Option.some.inj h1]
  exact BitVec.ofInt_natCast ..

/-- `ja` after a comparison. -/
theorem ja_eval {env : Env} (a b : Sym) :
    ((SBool.cmp .ult .W64 a b).not.and (SBool.cmp .eq .W64 a b).not).eval env = decide ((b.eval env).toNat < (a.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, BitVec.toNat_eq]
  omega

/-- `jbe` after a comparison. -/
theorem jbe_eval {env : Env} (a b : Sym) : ((SBool.cmp .ult .W64 a b).or (SBool.cmp .eq .W64 a b)).eval env = decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_eq]
  omega

/-- `jb` after a comparison. -/
theorem jb_eval {env : Env} (a b : Sym) : (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

theorem Word.of_dmem {m m' : MachineData} {l : Label} {n v : Nat} (h : Word m l n v) (hd : m'.dmem = m.dmem) : Word m' l n v :=
  ⟨hd ▸ h.mapped, h.noWrap, hd ▸ h.val⟩

end

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval env = (HAdd.hAdd (a.eval env) (b.eval env) : BitVec 64) := by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = (HSub.hSub (a.eval env) (b.eval env) : BitVec 64) := by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

theorem ev_lit (x : Nat) : (Sym.lit x).eval env = BitVec.ofNat 64 x := rfl

end

end

/-- `offs [...]`: `offsets`, and then linear arithmetic for each part. -/
macro "offs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (offsets [$ls,*]; (repeat' apply And.intro) <;> (intros; omega)))

/-- `role` proves that a register's new value is its role: linear arithmetic of 64-bit numbers. -/
macro "role" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [ev_add, ev_sub, ev_reg, ev_lit, Env.ofMachine_regs, Val.val, BitVec.ofInt_add, BitVec.reduceOfInt, BitVec.ofInt_natCast, $ls,*]; bv_omega))

public section

variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {F : Frame} {k i j : Nat} {m : MachineData} {ρ ρ' : Roles} {V V' : OHeld} {C C' : Int → Prop} {st : MachineState} {R : MachineState → Prop} {cuts : List Nat}

theorem At.conv (h : At F m k i ρ V C st) (hρ : ρ'.Ok F st.data.regs.get64) (hV : ∀ r p, V' r = some p → V r = some p) (hC : ∀ j, C' j ↔ C j) : At F m k i ρ' V' C' st :=
  ⟨h.pc, h.tr, hρ, h.inv.conv hV hC⟩

/-- **A run of vector moves.** -/
theorem At.ops (h : At F m k i ρ V C st) (hp : Placed code k) (hF : F.Ok) {ops : List VOp} (hl : F.fill = none ∨ ops.all (fun o ↦ !o.isLoad) = true) {n : Nat} (hops : ((code.drop i).take n).mapM vop = some ops) (hn : ops.length = n)
    (hg : OGoods F ρ ops V C) (hR : ∀ st', st'.data.regs = st.data.regs → At F m k (i + n) ρ (oheldAfter ρ ops V) (ocopiedAfter ρ ops C) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  exact ops_then hp hops hn hF hl h.roles h.inv hg fun m' hs hI ↦ hR _ hs.1 ⟨rfl, h.tr.sameRegs hs, by rw [hs.1]; exact h.roles, hI⟩

/-- A symbolic state that a stretch without moves may leave. -/
@[expose] def okS (S : SState) : Bool := quiet S && keepsT S

/-- **A stretch without vector moves.** -/
theorem At.walk (h : At F m k i ρ V C st) (hp : Placed code k) {S : SState} {cs : List (SBool × Bool)} (hw : run code jt cuts i gprInit = some [⟨cs, S, .at j⟩]) (hS : okS S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok F g)
    (hR : ∀ st', At F m k j ρ' V C st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [okS, Bool.and_eq_true] at hS
  refine walk0 hp hw (by simp [hS.1]) ⟨trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ hR _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩, trivial⟩

/-- **A stretch without vector moves that ends in a branch.** -/
theorem At.branch (h : At F m k i ρ V C st) (hp : Placed code k) {S : SState} {c : SBool} {j1 j2 : Nat}
    (hw : run code jt cuts i gprInit = some [⟨[(c, true)], S, .at j1⟩, ⟨[(c, false)], S, .at j2⟩]) (hS : okS S = true)
    (hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine st.data [])) → ρ'.Ok F g)
    (h1 : c.eval (Env.ofMachine st.data []) = true → ∀ st', At F m k j1 ρ' V C st' → Eventually (step1 Host.exe) R st')
    (h2 : c.eval (Env.ofMachine st.data []) = false → ∀ st', At F m k j2 ρ' V C st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [okS, Bool.and_eq_true] at hS
  refine walk0 hp hw (by simp [hS.1]) ⟨trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ h1 h'.2.1.1 _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩,
      fun st' h' hq ↦ h2 h'.2.1.1 _ ⟨h'.2.2, h.tr.walk rfl h'.1 hS.2 hq.df, hρ _ h'.1.regs, h.inv.quiet hq⟩, trivial⟩

/-- **The return**, with all copied. -/
theorem At.done (h : At F m k i ρ V C st) (hp : Placed code k) (he : Call m F) (hi : (code.drop i).take 2 = vzRet) (hC : ∀ j : Int, 0 ≤ j → j < F.n → C j) :
    Eventually (step1 Host.exe) (Returned m F) st := finish hp hi he h.pc h.tr h.inv hC

omit [Host] in
/-- `or $(2^k - 1)`. -/
theorem or_low (x : BitVec 64) (b : Nat) (hb : b ≤ 64) : (x ||| BitVec.ofNat 64 (2 ^ b - 1)).toNat = x.toNat - x.toNat % 2 ^ b + (2 ^ b - 1) := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hl : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : x.toNat - x.toNat % 2 ^ b = 2 ^ b * (x.toNat / 2 ^ b) := by have := Nat.div_add_mod x.toNat (2 ^ b); omega
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : i < b
  · simp [h]
  · simp [h, show i - b + b = i by omega]

omit [Host] in
/-- `and $-2^k`. -/
theorem and_high (x : BitVec 64) (b : Nat) (hb : b ≤ 64) : (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ b)).toNat = x.toNat - x.toNat % 2 ^ b := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hl : 2 ^ b * 2 ^ (64 - b) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hq : 0 < 2 ^ (64 - b) := Nat.two_pow_pos _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e : x.toNat - x.toNat % 2 ^ b = 2 ^ b * (x.toNat / 2 ^ b) + 0 := by have := Nat.div_add_mod x.toNat (2 ^ b); omega
  have e' : 2 ^ 64 - 2 ^ b = 2 ^ b * (2 ^ (64 - b) - 1) + 0 := by rw [Nat.mul_sub, hl]; omega
  rw [e, e']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_mul_add _ hp, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : i < b
  · simp [h]
  · simp only [h, ↓reduceIte, show i - b + b = i by omega]
    by_cases h' : i < 64
    · simp [show i - b < 64 - b by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp

end

@[expose] public section

/-- The registers that a block may overwrite. -/
def scratch (r : Reg64) : Bool := !(calleeSaved r || r == .rax || r == .rsp)

/-- `ret`. -/
def ret1 : List Directive := [.instr (.regular .W64 .W64 .ret)]

end

public section

variable {m : MachineData}

theorem HoldsR.congr {F : Frame} {g g' : Reg64s} {r : Reg64} {w : Width} {o : Int} (h : HoldsR F g r w o) (hg : g'.get64 r = g.get64 r) : HoldsR F g' r w o := fun i hi ↦ by
  have : lowz g' r w = lowz g r w := by unfold lowz; rw [get_low, get_low, hg]
  rw [this]; exact h i hi

theorem allOf_of_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_of_mem fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

/-- The registers' roles that a write of the registers `rs` leaves. -/
theorem Roles.Ok.keep {F : Frame} {g g' : Reg64 → BitVec 64} {ρ ρ' : Roles} (h : ρ.Ok F g) (rs : List Reg64) (hg : ∀ q, q ∉ rs → g' q = g q)
    (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all rs fun q ↦ decide (p.1 ≠ q)) = ρ') : ρ'.Ok F g' := by
  subst hρ
  refine allOf_of_mem fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  rw [hg p.1 (fun h ↦ by simpa using List.all_eq_true.mp h2 _ h)]
  exact mem_of_allOf h h1

theorem Track.keep {m1 m2 : MachineData} (h : Track m m1) (rs : List Reg64) (hs : rs.all scratch = true) (hg : ∀ q, q ∉ rs → m2.regs.get64 q = m1.regs.get64 q) (hdf : m2.df = m1.df) :
    Track m m2 := by
  have hs : ∀ q, scratch q = false → q ∉ rs := fun q hq hm ↦ by rw [List.all_eq_true.mp hs q hm] at hq; cases hq
  exact ⟨(hg _ (hs _ rfl)).trans h.rax, (hg _ (hs _ rfl)).trans h.rsp, fun r hr ↦ (hg _ (hs _ (by simp [scratch, hr]))).trans (h.saved r hr), hdf.trans h.df⟩

variable [Host] {code : List Directive} {F : Frame} {k i : Nat} {ρ ρ' : Roles} {V : OHeld} {C : Int → Prop} {st : MachineState} {R : MachineState → Prop}

theorem one_at (hp : Placed code k) {d : Directive} (hd : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) := by
  have : [d].IsInfixAt code i := List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by simpa using hj
    exact hd
  exact this.trans hp.1 (by simp)

/-- **A scalar load**, before any store. -/
theorem At.sload (h : At F m k i ρ V C st) (hp : Placed code k) (hF : F.Ok) (hfill : F.fill = none) {w : Width} {r : Reg64} {a : Adr} {o : Int} (hs : code[i]?.bind sop = some (.load w r a))
    (ha : a.val ρ = some (.src o)) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ F.n) (hC : ∀ j, ¬ C j) (hr : scratch r = true) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [r] fun q ↦ decide (p.1 ≠ q)) = ρ')
    (hR : ∀ st', At F m k (i + 1) ρ' V C st' → (∀ q, q ≠ r → st'.data.regs.get64 q = st.data.regs.get64 q) → st'.data.status = st.data.status → HoldsR F st'.data.regs r w o →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA := Adr.at_eq h.roles ha
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At F m k (i + 1) ρ' V C s ∧ (∀ q, q ≠ r → s.data.regs.get64 q = d0.regs.get64 q) ∧
      s.data.status = d0.status ∧ HoldsR F s.data.regs r w o)
    (sload_all hs (by rw [hA]; exact h.inv.inv.mapped (mapped_at hF.mapS h0 hn)) _ _ fun m' hk hm hg hv ↦ ?_)) fun s hs ↦ hR s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hg' : ∀ q, q ∉ [r] → m'.regs.get64 q = d0.regs.get64 q := fun q hq ↦ hg q (by simpa using hq)
  refine ⟨⟨rfl, h.tr.keep [r] (by simp [hr]) hg' hk.df, Roles.Ok.keep h.roles [r] hg' hρ, h.inv.quiet ⟨hm, fun q ↦ by rw [hk.zmms], hk.df⟩⟩, hg, hk.status, fun i hi ↦ ?_⟩
  rw [hv i hi, hA, h.inv.inv.same _ fun ⟨j, hj, _⟩ ↦ hC j hj, BitVec.add_assoc F.D, F.byte_src hfill, ← BitVec.add_assoc]
  rfl

/-- **A scalar store.** -/
theorem At.sstore (h : At F m k i ρ V C st) (hp : Placed code k) (hF : F.Ok) {w : Width} {r : Reg64} {a : Adr} {o : Int} (hs : code[i]?.bind sop = some (.store w a r))
    (ha : a.val ρ = some (.dst o)) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ F.n) (hv : HoldsR F st.data.regs r w o)
    (hR : ∀ st', At F m k (i + 1) ρ V (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) st' → st'.data.regs = st.data.regs → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA := Adr.at_eq h.roles ha
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At F m k (i + 1) ρ V (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) s ∧ s.data.regs = d0.regs)
    (sstore_all hs (by rw [hA]; exact h.inv.inv.mapped (mapped_at hF.mapD h0 hn)) _ _ fun m' hk hm hd ↦ ?_)) fun s hs ↦ hR s hs.1 hs.2
  rw [hA] at hd
  exact ⟨⟨rfl, h.tr.keep [] rfl (fun q _ ↦ by rw [hm]) hk.df, by rw [hm]; exact h.roles, h.inv.write hF (fun q ↦ by rw [hk.zmms]) h0 hn hv hd⟩, hm⟩

/-- **`rep movsb`** from the offset `a` to the end. -/
theorem At.movsb (h : At F m k i ρ V C st) (hp : Placed code k) (hF : F.Ok) (hfill : F.fill = none) (hdf : m.df = false) (hd : code[i]? = some repMovsb) (hf : F.D.toNat < F.S.toNat ∨ F.S.toNat + F.n ≤ F.D.toNat)
    (hC : ∀ j, ¬ C j) {a : Nat} (hn64 : F.n - a < 2 ^ 64) (ha : a ≤ F.n) (hsi : st.data.regs.get64 .rsi = F.S + BitVec.ofInt 64 a) (hdi : st.data.regs.get64 .rdi = F.D + BitVec.ofInt 64 a)
    (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (F.n - a)) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [Reg64.rsi, .rdi, .rcx] fun q ↦ decide (p.1 ≠ q)) = ρ')
    (hR : ∀ st', At F m k (i + 1) ρ' V (fun j ↦ (a : Int) ≤ j ∧ j < F.n) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  dsimp only at hsi hdi hcx
  have hc : (d0.regs.get64 .rcx).toNat = F.n - a := by
    rw [hcx]
    exact Nat.mod_eq_of_lt hn64
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At F m k (i + 1) ρ' V (fun j ↦ (a : Int) ≤ j ∧ j < F.n) s)
    (movsb_all (m := d0) hF hfill hf (h.tr.df.trans hdf) (Int.natCast_nonneg a) (by omega) hsi hdi (h.inv.conv (fun _ _ h ↦ h) fun j ↦ ⟨fun h ↦ h.elim, fun h ↦ hC j h⟩) _ _ fun m' hk hI ↦ ?_)) fun s hs ↦ hR s hs
  have hg' : ∀ q, q ∉ [Reg64.rsi, .rdi, .rcx] → m'.regs.get64 q = d0.regs.get64 q := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hk.regs q hq.1 hq.2.1 hq.2.2
  exact ⟨rfl, h.tr.keep _ (by decide) hg' hk.df, Roles.Ok.keep h.roles _ hg' hρ, hI.conv (fun _ _ h ↦ h) fun j ↦ by omega⟩

/-- **The return without `vzeroupper`.** -/
theorem At.done1 (h : At F m k i ρ V C st) (hp : Placed code k) (he : Call m F) (hi : (code.drop i).take 1 = ret1) (hC : ∀ j : Int, 0 ≤ j → j < F.n → C j) :
    Eventually (step1 Host.exe) (Returned m F) st :=
  ret_all (ds := ret1) (S' := sEnd) hp hi (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide) he h.pc h.tr h.inv hC

end

public section

/-! ## Numbers in registers -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem lo32 (x : BitVec 64) : (low .W32 x).toNat = x.toNat % 2 ^ 32 := toNat_low .W32 x

omit [Kraken.Labels] in
theorem ex32 (x : BitVec 32) : (ext .W32 x).toNat = x.toNat := by
  show (x.setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem sub32 (a b : Sym) : ((Sym.bin .sub .W32 a b).eval env).toNat = (2 ^ 32 - (b.eval env).toNat % 2 ^ 32 + (a.eval env).toNat % 2 ^ 32) % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env) - low .W32 (b.eval env))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_sub _ _).trans ?_
  rw [lo32, lo32]

theorem add32 (a b : Sym) : ((Sym.bin .add .W32 a b).eval env).toNat = ((a.eval env).toNat % 2 ^ 32 + (b.eval env).toNat % 2 ^ 32) % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env) + low .W32 (b.eval env))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_add _ _).trans ?_
  rw [lo32, lo32]

theorem and32 (a : Sym) (b : Nat) (hb : b ≤ 32) : ((Sym.bin .and .W32 a (.lit (2 ^ b - 1))).eval env).toNat = (a.eval env).toNat % 2 ^ b := by
  have hp : 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
  have h0 : 0 < 2 ^ b := Nat.two_pow_pos b
  show (ext .W32 (low .W32 (a.eval env) &&& low .W32 (BitVec.ofNat 64 (2 ^ b - 1)))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_and _ _).trans ?_
  rw [lo32, lo32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]

theorem shr64 (a : Sym) (c : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 c) = c) : ((Sym.bin .shr .W64 a (.lit c)).eval env).toNat = (a.eval env).toNat / 2 ^ c := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hc]
  show ((a.eval env) >>> c).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem jbe32 (a b : Sym) : ((SBool.cmp .ult .W32 a b).or (.cmp .eq .W32 a b)).eval env = decide ((a.eval env).toNat % 2 ^ 32 ≤ (b.eval env).toNat % 2 ^ 32) := by
  rw [Bool.eq_iff_iff]
  show (decide ((low .W32 (a.eval env)).toNat < (low .W32 (b.eval env)).toNat) || (low .W32 (a.eval env) == low .W32 (b.eval env))) = true ↔ _
  rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  omega

theorem ja32 (a b : Sym) : ((SBool.cmp .ult .W32 a b).not.and (SBool.cmp .eq .W32 a b).not).eval env = decide ((b.eval env).toNat % 2 ^ 32 < (a.eval env).toNat % 2 ^ 32) := by
  rw [Bool.eq_iff_iff]
  show (!decide ((low .W32 (a.eval env)).toNat < (low .W32 (b.eval env)).toNat) && !(low .W32 (a.eval env) == low .W32 (b.eval env))) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  omega

theorem jne32 (a : Sym) : ((SBool.cmp .eq .W32 a (.lit 0)).not).eval env = decide ((a.eval env).toNat % 2 ^ 32 ≠ 0) := by
  rw [Bool.eq_iff_iff]
  show (!(low .W32 (a.eval env) == low .W32 (0#64))) = true ↔ _
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  exact Iff.rfl

theorem jne64 (a : Sym) : ((SBool.cmp .eq .W64 a (.lit 0)).not).eval env = decide ((a.eval env).toNat ≠ 0) := by
  rw [Bool.eq_iff_iff]
  show (!(low .W64 (a.eval env) == low .W64 (0#64))) = true ↔ _
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, low_W64, low_W64, ← BitVec.toNat_inj, decide_eq_true_eq]
  exact Iff.rfl

end

/-- A small number in a register. -/
theorem num_of {F : Frame} {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = (Val.num (n : Int)).val F := by
  subst h
  show x = BitVec.ofInt 64 (x.toNat : Int)
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem of_num {F : Frame} {x : BitVec 64} {n : Nat} (h : x = (Val.num (n : Int)).val F) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h]
  show (BitVec.ofInt 64 (n : Int)).toNat = n
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- A register that a stretch keeps. -/
theorem kreg [Kraken.Labels] {d : MachineData} {S : SState} {g : Reg64 → BitVec 64} (hg : ∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine d [])) {r : Reg64} (h : S.reg r = some (.reg r)) {x : BitVec 64}
    (h' : d.regs.get64 r = x) : g r = x := (hg _ _ h).trans h'

end

end ProverGlibc
