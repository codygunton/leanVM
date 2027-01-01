module

public import ProverX64V3Clmul.Whir.RoundMsg.Call
public import ProverX64V3Clmul.Whir.AdjacentDots.Terms
import all ProverX64V3Clmul.Whir.RoundMsg.State
import all ProverX64V3Clmul.Whir.RoundMsg.Edges
import all ProverX64V3Clmul.Whir.RoundMsg.Walks

/-!
# `round_msg_lsb`'s claim closure: one task, and the return (x86-64)

`s46`, `s80` the first task, on a full slot and on an empty one; `s126` a later one; `turn`: **one task**; `leave`: **the return**.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq accW noH num_eq nv_lit nv_add nv_mul nv_shl nv_ite nv_lt nv_eq nv_not nv_sub pv_add pv_add' pv_zero edgeC)

set_option Elab.async false

/-! ## The values of the edges' ghosts -/

def add (a b : Sym) : Sym := .bin .add .W64 a b
/-- `24 * 2048` times the first task's number. -/
def ofs1 : Sym := add (.bin .shl .W64 shl11 (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 shl11 (.lit 3)) (.lit 2))
def ofs2 : Sym := .bin .shl .W64 (add (.var 4) (.bin .mul .W64 (.var 4) (.lit 2))) (.lit 14)
/-- The second task's offsets. -/
def second : List (Nat × Sym) :=
  [(51, add shl11 (.lit 4096)), (52, add shl11 (.lit 2048)), (53, .bin .xor .W64 shl11 (.lit (2 ^ 64 - 2048))), (54, add (.lit 49152) (add ofs2 (.var 28))),
    (55, add (.lit 49152) (add ofs2 (.var 27))), (56, add (.var 3) (.un .not .W64 (.var 4)))]
def xorS (i : Nat) : Sym := .bin .xor .W64 (.var (60 + i)) (.var (80 + i))
def newS (i : Nat) : Sym := .var (80 + i)
def minS : Sym := .ite (.cmp .ult .W64 (.var 33) (.var 51)) (.var 33) (.var 51)

def highC (σ : List (Nat × Sym)) : Bool := σ.all fun p ↦ decide (50 ≤ p.1)

theorem v69_126 : (highC g69_126 && valsC g69_126 second && accC g69_126 60 xorS) = true := by decide +kernel
theorem v101_126 : (highC g101_126 && valsC g101_126 second && accC g101_126 60 newS) = true := by decide +kernel
theorem v69_167 : (highC g69_167 && accC g69_167 60 xorS) = true := by decide +kernel
theorem v101_167 : (highC g101_167 && accC g101_167 60 newS) = true := by decide +kernel
theorem v151_167 : (highC g151_167 && accC g151_167 60 xorS) = true := by decide +kernel
theorem v151_126 : (highC g151_126 && valsC g151_126 [(51, add (.lit 2048) (.var 51)), (52, .var 57), (53, add (.lit (2 ^ 64 - 2048)) (.var 53)), (54, add (.lit 49152) (.var 54)),
    (55, add (.lit 49152) (.var 55)), (56, .bin .sub .W64 (.var 56) (.lit 1))] && accC g151_126 60 xorS) = true := by decide +kernel

/-- The arguments of the calls for the first task, `t` its state. -/
def firstArgs (t : SState) (o : Nat) : Prop := (t.reg .rdi = some (.ptr 0 o) ∧ t.reg .rsp = some (.ptr 0 0)) ∧ t.reg .rsi = some (add ofs1 (.var 27)) ∧
  t.reg .rcx = some (add (.var 28) ofs1) ∧ t.reg .rdx = some (.bin .sub .W64 (endS shl11) shl11) ∧ t.reg .r8 = some (.bin .sub .W64 (endS shl11) shl11)

theorem a46 : firstArgs w46.S3 160 := by unfold firstArgs; decide +kernel
theorem a80 : firstArgs w80.S3 256 := by unfold firstArgs; decide +kernel
theorem a126 : (w126.S3.reg .rdi = some (.ptr 0 (160 : Nat)) ∧ w126.S3.reg .rsp = some (.ptr 0 0)) ∧ w126.S3.reg .rsi = some (.var 55) ∧ w126.S3.reg .rcx = some (.var 54) ∧
  w126.S3.reg .rdx = some (add (.var 53) minS) ∧ w126.S3.reg .r8 = some (add (.var 53) minS) ∧ g151 = [(57, add (.var 52) (.lit 2048))] := by decide +kernel

variable [Host] {E : MsgEnv} {F G : ℕ → F192} {S : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}
  {k ka : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The regions of every cut. -/
abbrev regsOk (C : Cut2) : Bool := Slots.regsC 400 C [(5, 16), (20, 24), (21, 8), (22, 40), (23, 8), (24, 8)] [(26, 104)]

/-- **An edge**: a leaf of the walk from `A'` is at `C`. -/
theorem nextM (h : Hyp E F G S B e tb c m) {A' C : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 400 (cl E F G S tb c m).Out noH A' P g st) (hP : Pc E F G S tb c m g st.data) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data)
    (hpc : st1.pc = Host.addrOf (k + C.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {new : List (Sym × Nat × Int)}
    (hok : edgeC σ A' C 8 T lim dirtyF new = true) (hl : limC 400 A' lim dirtyF = true) (hσ : highC σ = true) (hRA : regsOk A' = true) (hRC : regsOk C = true)
    (hal : ∀ q ∈ new, q.1.eval (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data) =
      (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP' : Pc E F G S tb c m (gOf σ (A'.envAt k g st.data)) st1.data → P' (gOf σ (A'.envAt k g st.data)) st1.data) : AtM k (cl E F G S tb c m) C P' st1 := by
  have hlow : ∀ j < 50, gOf σ (A'.envAt k g st.data) j = gJ E tb c m j := fun j hj ↦ (gOf_low hσ hj).trans (hP.low j hj)
  have hR := h.regs hP.low hRA
  exact ⟨_, edgeX h.good hA hR hm hpc hok hl (h.regs hlow hRC) hal (hP' ⟨(leafX h.good hA hR hm (edgeC_low hok).1 hl).1 hP.keep, hlow⟩)⟩

/-- The slot's address, at the claim's end. -/
theorem slot_alias {C : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hb : (C.envAt k g d).base 7 = g 26) (hl : ∀ j < 50, g j = gJ E tb c m j) :
    ∀ q ∈ c167.aliases, q.1.eval (C.envAt k g d) = (C.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  have hq' : q ∈ [(Sym.bin .add .W64 slotO (.var 30), 7, (0 : Int))] := hq
  rw [List.mem_singleton.mp hq']
  have v38 : (Sym.var 38).eval (C.envAt k g d) = BitVec.ofNat 64 c.worker := hl 38 (by decide)
  have v30 : (Sym.var 30).eval (C.envAt k g d) = E.slots := hl 30 (by decide)
  refine (pv_add' (nv_shl v38 (by decide)) (pv_zero v30)).trans ?_
  show _ = (C.envAt k g d).base 7 + 0#64
  rw [hb, hl 26 (by decide), BitVec.add_zero, Nat.add_zero, Nat.mul_comm]
  rfl

/-- **To the second task**, from the return of the first one's call. -/
theorem to126 (h : Hyp E F G S B e tb c m) {g : Nat → BitVec 64} {env : Env} (hv : ∀ j < 50, env.vars j = gJ E tb c m j) {σ : List (Nat × Sym)}
    (hs : valsC σ second = true) (hg : ∀ j, g j = gOf σ env j) : Off E c (c.start + 1) g ∧ g 52 = BitVec.ofNat 64 (2048 * (c.start + 1)) := by
  have v4 : (Sym.var 4).eval env = BitVec.ofNat 64 c.start := (hv 4 (by decide)).trans (gJ_4 h)
  have v3 : (Sym.var 3).eval env = BitVec.ofNat 64 c.stop := (hv 3 (by decide)).trans (gJ_3 h)
  have v28 : (Sym.var 28).eval env = E.bp := hv 28 (by decide)
  have v27 : (Sym.var 27).eval env = E.fp := hv 27 (by decide)
  have hc := h.nums.2.1
  have s11 : shl11.eval env = BitVec.ofNat 64 (c.start * 2 ^ 11) := nv_shl v4 (by decide)
  have o2 : ofs2.eval env = BitVec.ofNat 64 ((c.start + c.start * 2) * 2 ^ 14) := nv_shl (nv_add v4 (nv_mul v4 2)) (by decide)
  refine ⟨⟨Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hg, valsC_get hs (s := add shl11 (.lit 4096)) (by simp [second])]
    exact (nv_add s11 (nv_lit 4096)).trans (num_eq (by omega))
  · rw [hg, valsC_get hs (s := .bin .xor .W64 shl11 (.lit (2 ^ 64 - 2048))) (by simp [second])]
    show BinOp.apply .xor .W64 (shl11.eval env) (BitVec.ofNat 64 (2 ^ 64 - 2048)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [s11, Nat.mul_comm c.start]
    exact neg_first c.start
  · rw [hg, valsC_get hs (s := add (.lit 49152) (add ofs2 (.var 28))) (by simp [second])]
    exact (pv_add' (nv_lit 49152) (pv_add' o2 (pv_zero v28))).trans (by congr 2; omega)
  · rw [hg, valsC_get hs (s := add (.lit 49152) (add ofs2 (.var 27))) (by simp [second])]
    exact (pv_add' (nv_lit 49152) (pv_add' o2 (pv_zero v27))).trans (by congr 2; omega)
  · rw [hg, valsC_get hs (s := add (.var 3) (.un .not .W64 (.var 4))) (by simp [second])]
    have e1 : (Sym.un .not .W64 (.var 4)).eval env = ~~~(BitVec.ofNat 64 c.start) := by
      show UnOp.apply .not .W64 ((Sym.var 4).eval env) = _
      rw [v4]
      simp only [UnOp.apply, low_W64, ext_W64]
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ?_
    rw [v3, e1]
    have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [hg, valsC_get hs (s := add shl11 (.lit 2048)) (by simp [second])]
    exact (nv_add s11 (nv_lit 2048)).trans (num_eq (by omega))

/-- The sums with a task's. -/
theorem acc_xor {σ : List (Nat × Sym)} {env : Env} (hs : accC σ 60 xorS = true) {s u : Sums} (h1 : Acc env.vars 60 s) (h2 : Acc env.vars 80 u) :
    Acc (gOf σ env) 60 (sxor s u) := fun i hi ↦ by
  rw [accC_get hs hi, half_sxor, ← h1 i hi, ← h2 i hi]
  show BinOp.apply .xor .W64 (env.vars (60 + i)) (env.vars (80 + i)) = _
  simp only [BinOp.apply, low_W64, ext_W64]

omit [Host] in
theorem szero_sxor (s : Sums) : sxor szero s = s := (sxor_comm _ _).trans (sxor_zero s)

/-- The first task's conditions: its elements are in the arrays. -/
theorem conds1 (h : Hyp E F G S B e tb c m) {env : Env} (hv : ∀ j < 50, env.vars j = gJ E tb c m j) : shl11.eval env = BitVec.ofNat 64 (2048 * c.start) ∧
    (endS shl11).eval env = BitVec.ofNat 64 (2048 * c.start + taskN E.n c.start) ∧ (SBool.cmp .ult .W64 (endS shl11) shl11).eval env = false ∧
      (over (endS shl11) (.var 33)).eval env = false ∧ (Sym.bin .sub .W64 (endS shl11) shl11).eval env = BitVec.ofNat 64 (taskN E.n c.start) := by
  have hn := h.nums
  have h1 := hn.2.2 _ hn.2.1
  have v4 : (Sym.var 4).eval env = BitVec.ofNat 64 c.start := (hv 4 (by decide)).trans (gJ_4 h)
  have v33 : env.vars 33 = BitVec.ofNat 64 E.n := hv 33 (by decide)
  have s11 : shl11.eval env = BitVec.ofNat 64 (2048 * c.start) := (nv_shl v4 (by decide)).trans (num_eq (by omega))
  have en := end_ev s11 v33 h1 (by omega)
  have hle : 2048 * c.start + taskN E.n c.start ≤ E.n := by unfold taskN; omega
  refine ⟨s11, en, ?_, over_ev en (b := .var 33) v33 (by omega) (by omega) hle, (nv_sub en s11 (Nat.le_add_right _ _)).trans (num_eq (Nat.add_sub_cancel_left _ _))⟩
  rw [nv_lt en s11 (by omega) (by omega), decide_eq_false_iff_not]
  omega

/-- The first task's arguments. -/
theorem args1 (h : Hyp E F G S B e tb c m) {env : Env} (hv : ∀ j < 50, env.vars j = gJ E tb c m j) {T : SState} {o : Nat} (ha : firstArgs T o) {d : MachineData} (hm : Match env T d) :
    reg d .rsi = E.fp + BitVec.ofNat 64 (49152 * c.start) ∧ reg d .rdx = BitVec.ofNat 64 (taskN E.n c.start) ∧ reg d .rcx = E.bp + BitVec.ofNat 64 (49152 * c.start) ∧
      reg d .r8 = BitVec.ofNat 64 (taskN E.n c.start) := by
  obtain ⟨-, a1, a2, a3, a4⟩ := ha
  obtain ⟨s11, -, -, -, en⟩ := conds1 h hv
  have v28 : (Sym.var 28).eval env = E.bp := hv 28 (by decide)
  have v27 : (Sym.var 27).eval env = E.fp := hv 27 (by decide)
  have o1 : ofs1.eval env = BitVec.ofNat 64 (49152 * c.start) := (nv_add (nv_shl s11 (by decide)) (nv_mul (nv_shl s11 (by decide)) 2)).trans (num_eq (by omega))
  exact ⟨((hm.regs _ _ a1).trans (pv_add' o1 (pv_zero v27))).trans (by rw [Nat.add_zero]), (hm.regs _ _ a3).trans en,
    ((hm.regs _ _ a2).trans (pv_add (pv_zero v28) o1)).trans (by rw [Nat.zero_add]), (hm.regs _ _ a4).trans en⟩

/-- **After the first task**: the next one, or the end. -/
theorem after1 {st : MachineState} (ht : c.start + 1 < c.stop ∧ AtM k (cl E F G S tb c m) c126 (P126 E F G S tb c m (c.start + 1)) st ∨
    c.start + 1 = c.stop ∧ AtM k (cl E F G S tb c m) c167 (P167 E F G S tb c m) st) : AtT k E F G S tb c m (c.start + 1) st := ht.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)

/-- The condition of the loop after the first task. -/
theorem last1 (h : Hyp E F G S B e tb c m) {env : Env} (hv : ∀ j < 50, env.vars j = gJ E tb c m j) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 4) (.lit 1)) (.var 3)).eval env = decide (c.start + 1 = c.stop) := by
  have v4 : (Sym.var 4).eval env = BitVec.ofNat 64 c.start := (hv 4 (by decide)).trans (gJ_4 h)
  have v3 : (Sym.var 3).eval env = BitVec.ofNat 64 c.stop := (hv 3 (by decide)).trans (gJ_3 h)
  have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
  have := h.nums.2.1
  exact nv_eq (nv_add v4 (nv_lit 1)) v3 (by omega) hs64

/-- The first task, on a full slot. -/
theorem s46 (hp : Placed RoundMsgLsbClosure2Closure1.code k) (hdots : DotsRun) (hka : Placed WhirAdjacentDots.code ka) (h : Hyp E F G S B e tb c m)
    (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {st : MachineState} (hA : AtM k (cl E F G S tb c m) c46 (P46 E F G S tb c m) st) :
    Eventually tr (AtT k E F G S tb c m (c.start + 1)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hcs := h.nums.2.1
  have hR := h.regs (C := c46) hP.low (by decide +kernel)
  obtain ⟨-, -, c1, c2, -⟩ := conds1 h (env := c46.envAt k g st.data) hP.low
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w46 ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c1.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨r1, r2, r3, r4⟩ := args1 h hP.low a46 hm
  refine Eventually.bindR (callD (C := c69) (o := 160) hdots hka h hl hcs (.inl rfl) hA hP.toPc hm hpc r69 rfl (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    (fun _ ↦ rfl) a46.1 r1 r2 r3 r4) fun st2 ⟨g2, hA2⟩ ↦ ?_
  obtain ⟨hP2, hout, hsm⟩ := hA2.p
  have hR2 := h.regs (C := c69) hP2.low (by decide +kernel)
  have hacc : Acc g2 60 (sumsAt E F G c m c.start) := fun i hi ↦ (hsm _ (by omega)).trans (hP.acc i hi)
  have hl1 := nv_not (last1 h (env := c69.envAt k g2 st2.data) hP2.low)
  refine At2.walkR hl hp hA2 (hR2.cutIn h.good hA2.fixed) w69 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : ¬ c.start + 1 = c.stop := of_decide_eq_true (hl1.symm.trans hc.1)
    have hv := v69_126
    simp only [Bool.and_eq_true] at hv
    refine .done _ (after1 (.inl ⟨by omega, nextM h hA2 hP2 hm hpc k69_126 (by decide +kernel) hv.1.1 (by decide +kernel) (by decide +kernel) (fun q hq ↦ by cases hq) fun hp ↦ ?_⟩))
    obtain ⟨o1, o2⟩ := to126 h (env := c69.envAt k g2 st2.data) hP2.low hv.1.2 (fun _ ↦ rfl)
    exact ⟨hp, o1, o2, by rw [sumsAt_succ (Nat.le_refl _)]; exact acc_xor hv.2 hacc hout⟩
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : c.start + 1 = c.stop := Decidable.not_not.mp (of_decide_eq_false (hl1.symm.trans hc.1))
    have hv := v69_167
    simp only [Bool.and_eq_true] at hv
    refine .done _ (after1 (.inr ⟨hz, nextM h hA2 hP2 hm hpc k69_167 (by decide +kernel) hv.1 (by decide +kernel) (by decide +kernel)
      (slot_alias rfl fun j hj ↦ (gOf_low hv.1 hj).trans (hP2.low j hj)) fun hp ↦ ⟨hp, ?_⟩⟩))
    rw [← hz, sumsAt_succ (Nat.le_refl _)]
    exact acc_xor hv.2 hacc hout

/-- The first task, on an empty slot. -/
theorem s80 (hp : Placed RoundMsgLsbClosure2Closure1.code k) (hdots : DotsRun) (hka : Placed WhirAdjacentDots.code ka) (h : Hyp E F G S B e tb c m)
    (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {st : MachineState} (hA : AtM k (cl E F G S tb c m) c80 (P80 E F G S tb c m) st) :
    Eventually tr (AtT k E F G S tb c m (c.start + 1)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hcs := h.nums.2.1
  have hR := h.regs (C := c80) hP.low (by decide +kernel)
  obtain ⟨-, -, c1, c2, -⟩ := conds1 h (env := c80.envAt k g st.data) hP.low
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w80 ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c1.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨r1, r2, r3, r4⟩ := args1 h hP.low a80 hm
  refine Eventually.bindR (callD (C := c101) (o := 256) hdots hka h hl hcs (.inr rfl) hA hP.toPc hm hpc r101 rfl (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    (fun _ ↦ rfl) a80.1 r1 r2 r3 r4) fun st2 ⟨g2, hA2⟩ ↦ ?_
  obtain ⟨hP2, hout, hsm⟩ := hA2.p
  have hR2 := h.regs (C := c101) hP2.low (by decide +kernel)
  have hl1 := last1 h (env := c101.envAt k g2 st2.data) hP2.low
  have hs : sumsAt E F G c m (c.start + 1) = taskU F G E.n c.start := by rw [sumsAt_succ (Nat.le_refl _), hP.acc, szero_sxor]
  refine At2.walkR hl hp hA2 (hR2.cutIn h.good hA2.fixed) w101 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : c.start + 1 = c.stop := of_decide_eq_true (hl1.symm.trans hc.1)
    have hv := v101_167
    simp only [Bool.and_eq_true] at hv
    refine .done _ (after1 (.inr ⟨hz, nextM h hA2 hP2 hm hpc k101_167 (by decide +kernel) hv.1 (by decide +kernel) (by decide +kernel)
      (slot_alias rfl fun j hj ↦ (gOf_low hv.1 hj).trans (hP2.low j hj)) fun hp ↦ ⟨hp, ?_⟩⟩))
    rw [← hz, hs]
    exact fun i hi ↦ (accC_get hv.2 hi).trans (hout i hi)
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : ¬ c.start + 1 = c.stop := of_decide_eq_false (hl1.symm.trans hc.1)
    have hv := v101_126
    simp only [Bool.and_eq_true] at hv
    refine .done _ (after1 (.inl ⟨by omega, nextM h hA2 hP2 hm hpc k101_126 (by decide +kernel) hv.1.1 (by decide +kernel) (by decide +kernel) (fun q hq ↦ by cases hq) fun hp ↦ ?_⟩))
    obtain ⟨o1, o2⟩ := to126 h (env := c101.envAt k g2 st2.data) hP2.low hv.1.2 (fun _ ↦ rfl)
    exact ⟨hp, o1, o2, by rw [hs]; exact fun i hi ↦ (accC_get hv.2 hi).trans (hout i hi)⟩

/-- A later task. -/
theorem s126 (hp : Placed RoundMsgLsbClosure2Closure1.code k) (hdots : DotsRun) (hka : Placed WhirAdjacentDots.code ka) (h : Hyp E F G S B e tb c m)
    (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {t : Nat} (ht : t < c.stop) {st : MachineState} (hA : AtM k (cl E F G S tb c m) c126 (P126 E F G S tb c m t) st) :
    Eventually tr (AtT k E F G S tb c m (t + 1)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have ho := hP.off
  have hn := h.nums
  have h1 := hn.2.2 t ht
  have hR := h.regs (C := c126) hP.low (by decide +kernel)
  have v33 : (Sym.var 33).eval (c126.envAt k g st.data) = BitVec.ofNat 64 E.n := hP.low 33 (by decide)
  have v52 : (Sym.var 52).eval (c126.envAt k g st.data) = BitVec.ofNat 64 (2048 * t) := hP.g52
  have v51 : (Sym.var 51).eval (c126.envAt k g st.data) = BitVec.ofNat 64 (2048 * (t + 1)) := ho.g51
  have en := end_ev v52 v33 h1 (by omega)
  have hle : 2048 * t + taskN E.n t ≤ E.n := by unfold taskN; omega
  have c1 : (SBool.cmp .ult .W64 (endS (.var 52)) (.var 52)).eval (c126.envAt k g st.data) = false := by
    rw [nv_lt en v52 (by omega) (by omega), decide_eq_false_iff_not]
    omega
  have c2 := over_ev en v33 (by omega) (by omega) hle
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := a126
  have mn : (add (.var 53) minS).eval (c126.envAt k g st.data) = BitVec.ofNat 64 (taskN E.n t) := by
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ?_
    have e1 : minS.eval (c126.envAt k g st.data) = BitVec.ofNat 64 (2048 * t + taskN E.n t) :=
      (nv_ite (nv_lt v33 v51 (by omega) (by omega)) v33 v51).trans (num_eq (by unfold taskN; split <;> omega))
    rw [e1, show (Sym.var 53).eval (c126.envAt k g st.data) = _ from ho.g53, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm (-_), BitVec.add_right_neg, BitVec.zero_add]
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w126 ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c1.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  · rintro st1 ⟨-, hc, -⟩; exact absurd (c2.symm.trans hc.1) (by decide)
  rintro st1 ⟨hm, -, hpc⟩
  refine Eventually.bindR (callD (C := c151) (o := 160) hdots hka h hl ht (.inl rfl) hA hP.toPc hm hpc r151 (by rw [a5]; rfl) (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    (fun _ ↦ rfl) a0 ((hm.regs _ _ a1).trans ho.g55) ((hm.regs _ _ a3).trans mn) ((hm.regs _ _ a2).trans ho.g54) ((hm.regs _ _ a4).trans mn)) fun st2 ⟨g2, hA2⟩ ↦ ?_
  obtain ⟨hP2, hout, hsm⟩ := hA2.p
  have sm : ∀ j < 80, j ≠ 57 → g2 j = g j := fun j hj hne ↦ (hsm j hj).trans (by
    rw [a5]
    unfold gOf sv
    rw [List.lookup_cons, show (j == 57) = false by simpa using hne]
    rfl)
  have w57 : (Sym.var 57).eval (c151.envAt k g2 st2.data) = BitVec.ofNat 64 (2048 * (t + 1)) := (hsm 57 (by decide)).trans (by
    rw [a5]
    exact (nv_add v52 (nv_lit 2048)).trans (num_eq (by omega)))
  have w56 : (Sym.var 56).eval (c151.envAt k g2 st2.data) = BitVec.ofNat 64 (c.stop - t) := (sm 56 (by decide) (by decide)).trans ho.g56
  have w51 : (Sym.var 51).eval (c151.envAt k g2 st2.data) = BitVec.ofNat 64 (2048 * (t + 1)) := (sm 51 (by decide) (by decide)).trans ho.g51
  have w54 : (Sym.var 54).eval (c151.envAt k g2 st2.data) = E.bp + BitVec.ofNat 64 (49152 * t) := (sm 54 (by decide) (by decide)).trans ho.g54
  have w55 : (Sym.var 55).eval (c151.envAt k g2 st2.data) = E.fp + BitVec.ofNat 64 (49152 * t) := (sm 55 (by decide) (by decide)).trans ho.g55
  have hs64 : c.stop < 2 ^ 64 := h.ent.rdx ▸ (reg m .rdx).isLt
  have hR2 := h.regs (C := c151) hP2.low (by decide +kernel)
  have hacc : Acc g2 60 (sumsAt E F G c m t) := fun i hi ↦ (sm _ (by omega) (by omega)).trans (hP.acc i hi)
  have d1 := nv_sub w56 (nv_lit 1) (by omega)
  have hl1 := nv_not (nv_eq d1 (nv_lit 0) (by omega) (by decide))
  have hsu := sumsAt_succ (E := E) (F := F) (G := G) (m := m) (Nat.le_of_lt ho.t1)
  refine At2.walkR hl hp hA2 (hR2.cutIn h.good hA2.fixed) w151 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : ¬ c.stop - t - 1 = 0 := of_decide_eq_true (hl1.symm.trans hc.1)
    have hv := v151_126
    simp only [Bool.and_eq_true] at hv
    refine .done _ (.inr (.inl ⟨by omega, nextM h hA2 hP2 hm hpc k151_126 (by decide +kernel) hv.1.1 (by decide +kernel) (by decide +kernel) (fun q hq ↦ by cases hq) fun hp ↦ ?_⟩))
    have hg := ho.t1
    refine ⟨hp, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, (valsC_get hv.1.2 (s := .var 57) (by simp)).trans w57, by rw [hsu]; exact acc_xor hv.2 hacc hout⟩
    · rw [valsC_get hv.1.2 (s := add (.lit 2048) (.var 51)) (by simp)]
      exact (nv_add (nv_lit 2048) w51).trans (num_eq (by omega))
    · rw [valsC_get hv.1.2 (s := add (.lit (2 ^ 64 - 2048)) (.var 53)) (by simp)]
      refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ?_
      rw [show (Sym.var 53).eval (c151.envAt k g2 st2.data) = _ from (sm 53 (by decide) (by decide)).trans ho.g53]
      show BitVec.ofNat 64 (2 ^ 64 - 2048) + _ = _
      rw [show BitVec.ofNat 64 (2 ^ 64 - 2048) = -BitVec.ofNat 64 2048 from by decide, Nat.mul_succ, BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_comm]
    · rw [valsC_get hv.1.2 (s := add (.lit 49152) (.var 54)) (by simp)]
      exact (pv_add' (nv_lit 49152) w54).trans (by rw [Nat.mul_succ, Nat.add_comm 49152])
    · rw [valsC_get hv.1.2 (s := add (.lit 49152) (.var 55)) (by simp)]
      exact (pv_add' (nv_lit 49152) w55).trans (by rw [Nat.mul_succ, Nat.add_comm 49152])
    · rw [valsC_get hv.1.2 (s := .bin .sub .W64 (.var 56) (.lit 1)) (by simp)]
      exact d1.trans (num_eq (by omega))
  · rintro st3 ⟨hm, hc, hpc⟩
    have hz : c.stop - t - 1 = 0 := Decidable.not_not.mp (of_decide_eq_false (hl1.symm.trans hc.1))
    have hv := v151_167
    simp only [Bool.and_eq_true] at hv
    have hts : t + 1 = c.stop := by omega
    refine .done _ (.inr (.inr ⟨hts, nextM h hA2 hP2 hm hpc k151_167 (by decide +kernel) hv.1 (by decide +kernel) (by decide +kernel)
      (slot_alias rfl fun j hj ↦ (gOf_low hv.1 hj).trans (hP2.low j hj)) fun hp ↦ ⟨hp, ?_⟩⟩))
    rw [← hts, hsu]
    exact acc_xor hv.2 hacc hout

/-! ## One task, and the return -/

/-- A cut of the claim keeps the memory. -/
theorem AtT.keep {t : Nat} {st : MachineState} (h : AtT k E F G S tb c m t st) : Keep (cl E F G S tb c m) st.data ∧ Kept m.dmem st.data.dmem := by
  rcases h with ⟨-, ⟨g, h⟩ | ⟨g, h⟩⟩ | ⟨-, g, h⟩ | ⟨-, g, h⟩
  · exact ⟨h.p.keep, h.kept⟩
  · exact ⟨h.p.keep, h.kept⟩
  · exact ⟨h.p.keep, h.kept⟩
  · exact ⟨h.p.keep, h.kept⟩

/-- **Between two states that keep the claim's memory**, only the slot and the stack change. -/
theorem moved (h : Hyp E F G S B e tb c m) {d d' : MachineData} (hK : Keep (cl E F G S tb c m) d) (hK' : Keep (cl E F G S tb c m) d') (hk : Kept m.dmem d'.dmem) :
    Moved S (E.slotV c.worker) m d.dmem d'.dmem := by
  have out : ∀ q, ¬ (E.slotV c.worker q ∨ scratch m S q) → ¬ (scratch m S q ∨ (cl E F G S tb c m).O q) := fun q hn hc ↦
    hc.elim (fun hc ↦ hn (.inr hc)) fun hc ↦ hc.elim (fun hc ↦ hn (.inl hc)) fun ⟨_, _, hc⟩ ↦ hc
  have same : ∀ q, ¬ (E.slotV c.worker q ∨ scratch m S q) → d'.dmem.get? q = d.dmem.get? q := fun q hn ↦ (hK'.2 q (out q hn)).trans (hK.2 q (out q hn)).symm
  refine ⟨same, fun q hq ↦ ?_⟩
  by_cases hn : E.slotV c.worker q ∨ scratch m S q
  · refine hk q (hn.elim (fun hv ↦ h.ent.mapped q (.inr (.inl hv))) fun hs ↦ LocalJob.mapped_at h.ent.stack.2.2 (LibcWitness.scratch_scratchRet hs))
  · rw [same q hn]; exact hq

/-- **One task.** -/
public theorem turn (hp : Placed RoundMsgLsbClosure2Closure1.code k) (hdots : DotsRun) (hka : Placed WhirAdjacentDots.code ka) (h : Hyp E F G S B e tb c m)
    (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {t : Nat} (ht : t < c.stop) {st : MachineState} (hA : AtT k E F G S tb c m t st) :
    Eventually tr (fun st' ↦ AtT k E F G S tb c m (t + 1) st' ∧ Moved S (E.slotV c.worker) m st.data.dmem st'.data.dmem) st := by
  have hK := hA.keep.1
  have run : Eventually tr (AtT k E F G S tb c m (t + 1)) st := by
    rcases hA with ⟨rfl, hA | hA⟩ | ⟨-, hA⟩ | ⟨rfl, -⟩
    · exact s46 hp hdots hka h hl hA
    · exact s80 hp hdots hka h hl hA
    · exact s126 hp hdots hka h hl ht hA
    · exact absurd ht (Nat.lt_irrefl _)
  exact run.monoR fun st' h' ↦ ⟨h', moved h hK h'.keep.1 h'.keep.2⟩

omit [Host] in
theorem slot_ok : (decide (wordOk [] [] c167.toCut c167.toCut w167.S0 ⟨7, 0, 8, .lit 1⟩ = true) &&
    (List.range 12).all fun i ↦ wordOk [] [] c167.toCut c167.toCut w167.S0 ⟨7, 8 + 8 * i, 8, .var (60 + i)⟩) = true := by decide +kernel

/-- **The return**: the slot holds the claim's sums too. -/
public theorem leave (hp : Placed RoundMsgLsbClosure2Closure1.code k) (h : Hyp E F G S B e tb c m) (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {st : MachineState}
    (hA : AtT k E F G S tb c m c.stop st) : Eventually tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧ Moved S (E.slotV c.worker) m st.data.dmem st'.data.dmem ∧
      ∀ ks, (E.K F G).I c.worker ks m.dmem → (E.K F G).I c.worker (ks ++ [c]) st'.data.dmem) st := by
  have hcs := h.nums.2.1
  have hK0 := hA.keep.1
  rcases hA with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, g, hA⟩
  · exact absurd h1 (by omega)
  · exact absurd h1 (Nat.lt_irrefl _)
  have hP := hA.p
  have hR := h.regs (C := c167) hP.low (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn h.good hA.fixed) w167 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin w167.S0 dirtyS = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hK := (leafX (lf := dirtyF) h.good hA hR hm hw (show limC 400 c167 dirtyS dirtyF = true by decide +kernel)).1 hP.keep
  refine .done _ ⟨e1, e2, e3.1, hK.1, moved h hK0 hK e3.2, fun ks hI ↦ ?_⟩
  have hok := slot_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hv : GOk [] [] (c167.envAt k g st.data) g := fun _ _ ↦ rfl
  have hb0 : (c167.envAt k g st.data).base 7 = E.slot c.worker := hP.low 26 (by decide)
  have h1 : ∀ i < 8, st1.data.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i) = some (Sym.byteOf 1#64 i) := fun i hi ↦ by
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c167.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c167.ret)).toBitVec) hv hm hok.1
    have := hby i hi
    rw [← show E.slot c.worker = b from hb0.symm.trans hb, Nat.zero_add] at this
    exact this
  have h2 : ∀ i < 96, st1.data.dmem.get? (E.slot c.worker + 8#64 + BitVec.ofNat 64 i) = some (sumsByte (sumsAt E F G c m c.stop) i) := fun i hi ↦ by
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c167.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c167.ret)).toBitVec) hv hm
      (List.all_eq_true.mp hok.2 (i / 8) (List.mem_range.mpr (by omega)))
    have := hby (i % 8) (by show i % 8 < 8; omega)
    rw [← show E.slot c.worker = b from hb0.symm.trans hb, show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    rw [sumsByte_eq _ hi, ← hP.acc (i / 8) (by omega)]
    exact this
  have hw1 : WordAt st1.data.dmem (E.slot c.worker) 8 1 := wordAt_of_digits (by decide) fun i hi ↦ by
    rw [h1 i hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]
    rfl
  obtain ⟨hf, hs⟩ := slotVal_of hw1 h2
  refine ⟨⟨fun _ ↦ by simp, fun _ ↦ hf⟩, fun _ ↦ hw1.2, hs.trans ?_⟩
  rw [total_append, ← hI.2.2]
  rfl

end ProverX64V3Clmul.Whir.RoundMsg
