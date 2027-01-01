module

public import ProverAsm.Bus.X64.Table.Jobs.GrpLoop
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.FoldLoop
public meta import ProverAsm.Bus.X64.Table.Jobs.TailTabs
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the code around a block's loops

- `head_step`: the block's four addresses; `one_step`: the row `8 k` of `eqr` is inside the slice, and the half whose products the message takes;
- `eq_step`: `eqr`'s eight elements are loaded and the block's sums are zero;
- `store_step`: the accumulators go to the worker's slot, and the next block or the next task follows.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- The word of the frame at RSP's offset `o`. -/
def FW (x : Cx) (d : MachineData) (o : Nat) (v : BitVec 64) : Prop := rdF x d (fL o 0) = v

/-- Eight elements in memory, side by side. -/
def EsW (d : DataMem) (a : BitVec 64) (f : Nat → F192) : Prop := ∀ l < 8, ∀ c < 3, WAt d a (24 * l + 8 * c) (limb (f l) c)

/-- The code's regions with one more at `a`. -/
abbrev bs1 (x : Cx) (a : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (a, n)]

def hp : Ph := { cp with lim := [(0, 288, 296)] }

/-- `at_one` is region `1`. -/
def op : Ph where
  sizes := [2088, 1]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.load 0 256 8, 1, 0)]
  lim := []

/-- `eqr`'s eight elements are region `1`. -/
def ep : Ph where
  sizes := [2088, 192]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rax) (.lit 8)), 1, 0)]
  lim := [(0, 56, 216), (0, 296, 872), (0, 1832, 2024)]

/-- The worker's slot is region `1`. -/
def sp : Ph where
  sizes := [2088, 800]
  ro := []
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
  bounds := [alignFact 1 32]
  lim := [(0, 1544, 1800), (1, 32, 800)]

def zeroU (_ : Nat) : F192Unreduced := ⟨0, 0, 0⟩

end

sym_walk w835 := run code (jumpTable code) cuts 835 (hp.S [])
sym_walk w1047 := run code (jumpTable code) cuts 1047 (op.S [])
sym_walk w1060 := run code (jumpTable code) cuts 1060 (ep.S [])
sym_walk w781 := run code (jumpTable code) cuts 781 (sp.S tailV)

theorem eq_places : (∀ S ∈ [w1060.S0, w1060.S1], writesWithin S ep.lim = true ∧ (∀ e ∈ eqFr, ∀ j < 4, symAt S (fL e.1 j) = some (.load 1 (8 * (e.2 + j)) 8)) ∧
    (∀ l < 8, ∀ c < 3, ∀ g, symAt S (locA l c g) = some (.lit 0)) ∧ (∀ l < 8, ∀ c < 3, ∀ g, symAt S (locB l c g) = some (.lit 0)) ∧
    ∀ r ∈ grpV, ∀ j, 4 ≤ j → j < 8 → symAt S (.vr r j) = some (.lit 0)) := by decide +kernel

theorem st_places : writesWithin w781.S0 sp.lim = true ∧ (∀ l < 8, ∀ c < 3, ∀ g, symAt w781.S0 (.mem 1 (32 + prodO l c g)) = some (accA l c g).sym) ∧
    (∀ l < 8, ∀ c < 3, ∀ g, symAt w781.S0 (.mem 1 (416 + prodO l c g)) = some (accB' l c g).sym) ∧
    (∀ l < 8, ∀ c < 3, ∀ g, symAt w781.S0 (accA l c g) = some (accA l c g).sym) ∧
    ∀ l < 8, ∀ c < 3, ∀ g, symAt w781.S0 (accB l c g) = some (accB' l c g).sym := by decide +kernel

public section

variable {x : Cx} {st st' : MachineState}

/-- A leaf of a walk, as a stretch. -/
theorem leaf_did [Host] {k i : Nat} {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) (h : Good x) {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab}
    (s : PSt p bs k i st.data vl b tab st) {S : SState} (hm : Match (p.env bs st.data) S st'.data) (hw : writesWithin S p.lim = true) {ch : List Reg64}
    (hc : sameRegs (p.S vl) S ch = true) {L : List (Nat × Nat)} (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L) {W : BitVec 64 → Prop}
    (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) : Did x st'.pc ch L W st st' where
  pc := rfl
  regs r hn := s.regs_same hm hc hn
  df := hm.df
  kept := hm.kept_ro s.wf
  same := (hm.sameOutside_within s.wf hw).mono fun a ⟨q, hq, c, n, hb, h2, h3⟩ ↦ by
    have hb : bs[q.1]? = some (c, n) := hb
    rcases Nat.eq_zero_or_pos q.1 with h0 | h0
    · rw [h0, hr.fr] at hb
      cases hb
      have h4 := h.room; have h5 := h.rsp
      have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      exact .inr ⟨q.2, hl q hq h0, by omega, by omega⟩
    · exact .inl (hW q hq h0 c n hb a h2 h3)

theorem FW.did {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {o : Nat} {v : BitVec 64} (hf : FW x st.data o v) (hD : Did x pc ch L W st st')
    (h : Good x) (hW : ∀ a, W a → x.O a) (ho : offL L (8 + o) = true) (hle : o + 16 ≤ x.fsz + 8) : FW x st'.data o v :=
  (rdF_did hD h hW ho (by omega)).trans hf

theorem SumF.did {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {loc : Nat → Nat → Bool → Loc} {u : Nat → F192Unreduced} (hs : SumF x st.data loc u)
    (hD : Did x pc ch L W st st') (h : Good x) (hW : ∀ a, W a → x.O a)
    (ho : ∀ l < 8, ∀ c < 3, ∀ g, (match loc l c g with | .mem _ o => offL L o && decide (o + 8 ≤ x.fsz + 8) | .vr _ _ => false) = true) : SumF x st'.data loc u := fun l h1 c h2 g ↦ by
  have := ho l h1 c h2 g
  rw [← hs l h1 c h2 g]
  cases hq : loc l c g with
  | vr r j => rw [hq] at this; cases this
  | mem r o =>
    rw [hq] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact rdF_did hD h hW this.1 this.2

theorem EqF.did {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {f : Nat → F192} (hs : EqF x st.data f)
    (hD : Did x pc ch L W st st') (h : Good x) (hW : ∀ a, W a → x.O a) (hf : x.fsz = 2080) (ho : ∀ e ∈ eqFr, ∀ j < 4, offL L (8 + e.1 + 8 * j) = true) : EqF x st'.data f := fun e he j hj ↦ by
  have : ∀ e ∈ eqFr, ∀ j < 4, 8 + e.1 + 8 * j + 8 ≤ 2088 := by decide
  exact (rdF_did hD h hW (ho e he j hj) (by rw [hf]; exact this e he j hj)).trans (hs e he j hj)

variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The regions with one more. -/
theorem AtF.rgs1 {i : Nat} (h : AtF x k i st) {p : Ph} {a : BitVec 64} {n : Nat} {b : Bool} (hro : p.ro = bif b then [1] else []) (ha : b = true → Obj x a n)
    (ha' : b = false → WObj x a n) :
    Rgs x p (bs1 x a n) := by
  refine ⟨by rw [h.fsz]; rfl, by rw [hro]; cases b <;> decide, fun i a' n' h0 hb hr ↦ ?_, fun i a' n' h0 hb hr ↦ ?_, fun i a1 n1 i' a2 n2 h0 h0' hne hb hb' _ _ ↦ ?_⟩
  · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
    obtain rfl : i = 1 := by omega
    cases hb
    cases b
    · rw [hro] at hr; cases hr
    · exact ha rfl
  · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
    obtain rfl : i = 1 := by omega
    cases hb
    cases b
    · exact ha' rfl
    · rw [hro] at hr; exact absurd (by simp) hr
  · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
    have hi' : i' < 2 := (List.getElem?_eq_some_iff.1 hb').1
    omega

/-- A word of the frame in a stretch's environment. -/
theorem fw_eval {i : Nat} (h : AtF x k i st) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) {o : Nat} {v : BitVec 64} (hf : FW x st.data o v) (ho : o ≤ 2072) :
    (Sym.load 0 (8 + o) 8).eval (p.env bs st.data) = v := (at_rdF hr (hr.wf h.good h.kept) (l := .mem 0 (8 + o)) (by simp [frOk, h.fsz]; omega)).trans hf

omit [Host] in
theorem rsp_bs1 (x : Cx) (a : BitVec 64) (n : Nat) {p : Ph} {d : MachineData} [Kraken.Labels] : (Sym.ptr 0 8).eval (p.env (bs1 x a n) d) = rspOf x.m0 - 2072#64 := (rsp_ptr x).symm

/-- **The block's addresses.** -/
theorem head_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (h : AtF x k 835 st) {w kk : Nat} {lo hi lu hu : BitVec 64}
    (hsi : reg st.data .rsi = BitVec.ofNat 64 w) (h8 : reg st.data .r8 = BitVec.ofNat 64 kk) (fl : FW x st.data 8 lo) (fh : FW x st.data 0 hi) (flu : FW x st.data 40 lu) (fhu : FW x st.data 32 hu)
    {R : MachineState → Prop} (cont : ∀ st', Did x (Host.addrOf (k + 1030)) [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r12] [(288, 296)] (fun _ ↦ False) st st' →
      reg st'.data .rax = off hi (192 * (kk * w)) → reg st'.data .rcx = off lo (192 * (kk * w)) → reg st'.data .rdi = off lu (192 * (kk * w)) → reg st'.data .rdx = off hu (192 * (kk * w)) →
      reg st'.data .r12 = off lo (192 * (kk * w)) → reg st'.data .rbx = 0 → reg st'.data .r8 = 0 → FW x st'.data 280 (BitVec.ofNat 64 kk) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hr, -⟩ := h.ctl (vl := []) (fun _ hm ↦ by cases hm)
  have hr : Rgs x hp [(rspOf x.m0 - 2080#64, 2088)] := ⟨hr.fr, hr.ro0, hr.ro, hr.own, hr.apart⟩
  have s0 : PSt hp [(rspOf x.m0 - 2080#64, 2088)] k 835 st.data [] (fun _ ↦ 0) [] st := hr.start h.good h.kept h.pc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) (by
      simp only [hp, cp, List.mem_singleton, forall_eq]
      exact h.rsp.trans (rsp_ptr x)) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
  let env := hp.env [(rspOf x.m0 - 2080#64, 2088)] st.data
  refine s0.segIf (S := w835.S0) (j := 1030) hlift hpl (hr.inB h.good) w835 ⟨trivial, trivial⟩ ⟨fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ ?_
  have em : (Sym.bin .mul .W64 (.reg .r8) (.reg .rsi)).eval env = BitVec.ofNat 64 (kk * w) := by
    show BinOp.apply .mul .W64 (reg st.data .r8) (reg st.data .rsi) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h8, hsi, ← BitVec.ofNat_mul]
  have e := eval192 em
  have eA : ∀ (o : Nat) (v : BitVec 64), o ≤ 2072 → FW x st.data o v → ∀ s : Sym, s.eval env = BitVec.ofNat 64 (192 * (kk * w)) →
      (Sym.bin .add .W64 (.load 0 (8 + o) 8) s).eval env = off v (192 * (kk * w)) ∧ (Sym.bin .add .W64 s (.load 0 (8 + o) 8)).eval env = off v (192 * (kk * w)) := fun o v ho hf s hs ↦ by
    have := fw_eval h hr hf ho
    have a1 : (Sym.load 0 (8 + o) 8).eval env = v := this
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at a1 ⊢
    rw [a1, hs]
    exact ⟨rfl, BitVec.add_comm ..⟩
  have D := leaf_did (ch := [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r12]) (L := [(288, 296)]) (W := fun _ ↦ False) hr h.good s0 hm (by decide) (by decide) (by decide) (by
    simp only [hp, List.mem_singleton, forall_eq, Nat.lt_irrefl, false_implies])
  rw [hpc] at D
  refine cont s1 D ((hm.regs .rax _ rfl).trans (eA 0 hi (by decide) fh _ e).2) ((hm.regs .rcx _ rfl).trans (eA 8 lo (by decide) fl _ e).1) ((hm.regs .rdi _ rfl).trans (eA 40 lu (by decide) flu _ e).2)
    ((hm.regs .rdx _ rfl).trans (eA 32 hu (by decide) fhu _ e).1) ((hm.regs .r12 _ rfl).trans (eA 8 lo (by decide) fl _ e).1) (hm.regs .rbx _ rfl) (hm.regs .r8 _ rfl) ?_
  have := s0.sym_eq hm (l := .mem 0 288) (s := .reg .r8) (by decide)
  exact (at_rdF hr (s0.wf' hm) (l := .mem 0 288) (by simp [frOk, h.fsz])).symm.trans (this.trans h8)

/-- **The row of `eqr` and the half of the products.** -/
theorem one_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (h : AtF x k 1047 st) {t0 kk el : Nat} {one : Bool} {lo hi aO eP : BitVec 64}
    (hax : reg st.data .rax = hi) (hcx : reg st.data .rcx = lo) (ft : FW x st.data 272 (BitVec.ofNat 64 t0)) (fk : FW x st.data 280 (BitVec.ofNat 64 kk))
    (fe : FW x st.data 24 (BitVec.ofNat 64 el)) (fa : FW x st.data 248 aO) (fp : FW x st.data 256 eP) (oO : Obj x aO 1)
    (bO : st.data.dmem.get? aO = some (if one then 1 else 0)) (hlt : 8 * (t0 + kk) + 8 ≤ el) (hel : el < 2 ^ 64) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1060)) [.rax, .rcx, .rdx, .rdi, .r8] [] (fun _ ↦ False) st st' → reg st'.data .rcx = (if one then hi else lo) →
      reg st'.data .rax = BitVec.ofNat 64 (24 * (t0 + kk)) → reg st'.data .rdx = eP → reg st'.data .r8 = BitVec.ofNat 64 kk → Eventually tr R st') : Eventually tr R st := by
  have hr : Rgs x op (bs1 x aO 1) := h.rgs1 (b := true) rfl (fun _ ↦ oO) (fun h ↦ by cases h)
  let env := op.env (bs1 x aO 1) st.data
  have eO : (Sym.load 0 256 8).eval env = aO := fw_eval (o := 248) h hr fa (by decide)
  have s0 : PSt op (bs1 x aO 1) k 1047 st.data [] (fun _ ↦ 0) [] st := hr.start h.good h.kept h.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) (by
      simp only [op, List.mem_singleton, forall_eq]
      exact h.rsp.trans (rsp_ptr x)) (fun _ hm ↦ by cases hm) (by
      simp only [op, List.mem_singleton, forall_eq]
      exact eO.trans (BitVec.add_zero _).symm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
  have ef : ∀ (o : Nat) (v : BitVec 64), o ≤ 2072 → FW x st.data o v → (Sym.load 0 (8 + o) 8).eval env = v := fun o v ho hf ↦ fw_eval h hr hf ho
  have e1 : (Sym.load 0 280 8).eval env = BitVec.ofNat 64 t0 := ef 272 _ (by decide) ft
  have e2 : (Sym.load 0 288 8).eval env = BitVec.ofNat 64 kk := ef 280 _ (by decide) fk
  have es : (Sym.bin .add .W64 (.load 0 288 8) (.load 0 280 8)).eval env = BitVec.ofNat 64 (t0 + kk) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at e1 e2 ⊢
    rw [e1, e2, Nat.add_comm, BitVec.ofNat_add]
  have ec : (Sym.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 288 8) (.load 0 280 8)) (.lit 8)) (.lit 7)).eval env = BitVec.ofNat 64 ((t0 + kk) * 8 + 7) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.load 0 288 8) (.load 0 280 8)).eval env) 8#64) 7#64 = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [es, show BitVec.ofNat 64 ((t0 + kk) * 8 + 7) = BitVec.ofNat 64 (t0 + kk) * 8#64 + 7#64 by rw [BitVec.ofNat_add _ 7, BitVec.ofNat_mul _ 8]]
  have c1 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.load 0 288 8) (.load 0 280 8)) (.lit 8)) (.lit 7)) (.load 0 32 8))).eval env = false := by
    have := eval_ult (t := .load 0 32 8) ec (ef 24 _ (by decide) fe) (by omega) hel
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp; omega
  refine s0.segIf (S := w1047.S1) (j := 1060) hlift hpl (hr.inB h.good) w1047 ⟨trivial, trivial, trivial⟩ ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ ?_
  · exact absurd (c1.symm.trans hcs.1) (by decide)
  have D := leaf_did (ch := [.rax, .rcx, .rdx, .rdi, .r8]) (L := []) (W := fun _ ↦ False) hr h.good s0 hm (by decide) (by decide) (by decide) (by simp [op])
  rw [hpc] at D
  refine cont s1 D ((hm.regs .rcx _ rfl).trans ?_) ((hm.regs .rax _ rfl).trans ?_) ((hm.regs .rdx _ rfl).trans (ef 256 _ (by decide) fp)) ((hm.regs .r8 _ rfl).trans e2)
  · have eb : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval env = one := by
      have hb := byteOf_load (env := env) (r := 1) (off := 0) (n := 1) (t := 0) (by decide) (by decide)
      have hg : env.mem0.get? (env.base 1 + BitVec.ofNat 64 (0 + 0)) = some (if one then 1 else 0) := by
        show st.data.dmem.get? (aO + 0#64) = _
        rw [BitVec.add_zero]
        exact bO
      rw [hg, Option.getD_some] at hb
      have hn := congrArg UInt8.toNat hb
      rw [byteOf_mod, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_mod] at hn
      simp only [SBool.eval, CmpOp.apply, Sym.eval]
      cases one
      · have : low .W8 (env.load 1 0 1) = 0 := by
          apply BitVec.eq_of_toNat_eq
          simpa [low, Width.bits] using hn
        rw [this]; rfl
      · have : low .W8 (env.load 1 0 1) ≠ low .W8 (BitVec.ofNat 64 0) := fun he ↦ by
          have := congrArg BitVec.toNat he
          simp [low, Width.bits] at this hn
          omega
        simpa using this
    show (if (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval env then reg st.data .rax else reg st.data .rcx) = _
    rw [eb, hax, hcx]
  · have : ∀ v : BitVec 64, (v <<< 3) + (v <<< 3) * 2#64 = v * 24#64 := fun v ↦ by
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
      have : ∀ a : BitVec 64, v * a + v * (a * 2#64) = v * (a + a * 2#64) := fun a ↦ (BitVec.mul_add ..).symm
      rw [this]
      rfl
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((Sym.bin .add .W64 (.load 0 288 8) (.load 0 280 8)).eval env) 3#64)
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 ((Sym.bin .add .W64 (.load 0 288 8) (.load 0 280 8)).eval env) 3#64) 2#64) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [es]
    have sc : shiftCount .W64 3#64 = 3 := rfl
    rw [sc, this, Nat.mul_comm 24, BitVec.ofNat_mul]

/-- **`eqr`'s elements are loaded, and the sums are zero.** -/
theorem eq_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (h : AtF x k 1060 st) {m : Nat} {eA v : BitVec 64} {fq : Nat → F192}
    (ha : reg st.data .rdx + reg st.data .rax * 8#64 = eA) (oE : Obj x eA 192) (vE : EsW st.data.dmem eA fq) (fm : FW x st.data 240 (BitVec.ofNat 64 m)) (hm64 : m < 2 ^ 64)
    (fv : FW x st.data 224 v) {R : MachineState → Prop}
    (none' : ∀ st', m = 0 → Did x (Host.addrOf (k + 400)) [.rdx, .rdi, .r14] [(56, 216), (296, 872), (1832, 2024)] (fun _ ↦ False) st st' → EqF x st'.data fq →
      SumF x st'.data locA zeroU → SumF x st'.data locB zeroU → Hi st'.data grpV → Eventually tr R st')
    (some' : ∀ st', 0 < m → Did x (Host.addrOf (k + 1115)) [.rdx, .rdi, .r14] [(56, 216), (296, 872), (1832, 2024)] (fun _ ↦ False) st st' → EqF x st'.data fq →
      SumF x st'.data locA zeroU → SumF x st'.data locB zeroU → Hi st'.data grpV → reg st'.data .rdi = 1 → reg st'.data .r14 = 0 → reg st'.data .rdx = v → Eventually tr R st') :
    Eventually tr R st := by
  have hr : Rgs x ep (bs1 x eA 192) := h.rgs1 (b := true) rfl (fun _ ↦ oE) (fun h ↦ by cases h)
  let env := ep.env (bs1 x eA 192) st.data
  have s0 : PSt ep (bs1 x eA 192) k 1060 st.data [] (fun _ ↦ 0) [] st := hr.start h.good h.kept h.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) (by
      simp only [ep, List.mem_singleton, forall_eq]
      exact h.rsp.trans (rsp_ptr x)) (fun _ hm ↦ by cases hm) (by
      simp only [ep, List.mem_singleton, forall_eq]
      show BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64 (reg st.data .rax) 8#64) = eA + 0#64
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ha, BitVec.add_zero]) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
  have em : (Sym.load 0 248 8).eval env = BitVec.ofNat 64 m := fw_eval (o := 240) h hr fm (by decide)
  have cz : (SBool.cmp .eq .W64 (.load 0 248 8) (.lit 0)).eval env = decide (m = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, em]
    by_cases h0 : m = 0
    · subst h0; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      omega
  have all : ∀ S ∈ [w1060.S0, w1060.S1], ∀ s1 : MachineState, Match env S s1.data → EqF x s1.data fq ∧ SumF x s1.data locA zeroU ∧ SumF x s1.data locB zeroU ∧ Hi s1.data grpV := by
    intro S hS s1 hm
    obtain ⟨-, p1, p2, p3, p4⟩ := eq_places S hS
    have wf1 := s0.wf' hm
    have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locA l c h) = true := by rw [h.fsz]; decide
    have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (locB l c h) = true := by rw [h.fsz]; decide
    have lE : ∀ e ∈ eqFr, ∀ j < 4, frOk x.fsz (fL e.1 j) = true := by rw [h.fsz]; decide
    have z : ∀ c g, half g (coef (zeroU 0) c) = 0 := fun c g ↦ by rcases c with _ | _ | c <;> cases g <;> first | rfl | (show (0#128 >>> 64).setWidth 64 = 0; decide)
    refine ⟨fun e he j hj ↦ ?_, fun l hl c hc g ↦ ?_, fun l hl c hc g ↦ ?_, fun r hr j h4 h8 ↦ s0.sym_eq hm (p4 r hr j h4 h8)⟩
    · rw [← at_rdF hr wf1 (lE e he j hj), s0.sym_eq hm (p1 e he j hj)]
      have hw : e.2 + j < 24 := by
        have : ∀ e ∈ eqFr, e.2 ≤ 20 := by decide
        have := this e he
        omega
      have hz : WAt st.data.dmem (off eA 0) (8 * (e.2 + j)) (limb (fq ((e.2 + j) / 3)) ((e.2 + j) % 3)) → (Sym.load 1 (8 * (e.2 + j)) 8).eval env = limb (fq ((e.2 + j) / 3)) ((e.2 + j) % 3) := fun hz ↦ by
        have := at_of_wAt (p := ep) (bs := bs1 x eA 192) (r := 1) (o := 0) (n := 192) (hr.wf h.good h.kept) rfl hz (by omega)
        rwa [Nat.zero_add] at this
      refine hz ?_
      have := vE ((e.2 + j) / 3) (by omega) ((e.2 + j) % 3) (by omega)
      rw [show off eA 0 = eA by simp [off]]
      rwa [show 24 * ((e.2 + j) / 3) + 8 * ((e.2 + j) % 3) = 8 * (e.2 + j) by omega] at this
    · rw [← at_rdF hr wf1 (lA l hl c hc g), s0.sym_eq hm (p2 l hl c hc g)]
      exact (z c g).symm
    · rw [← at_rdF hr wf1 (lB l hl c hc g), s0.sym_eq hm (p3 l hl c hc g)]
      exact (z c g).symm
  have D : ∀ S ∈ [w1060.S0, w1060.S1], ∀ s1 : MachineState, Match env S s1.data → Did x s1.pc [.rdx, .rdi, .r14] [(56, 216), (296, 872), (1832, 2024)] (fun _ ↦ False) st s1 := fun S hS s1 hm ↦
    leaf_did (ch := [.rdx, .rdi, .r14]) (W := fun _ ↦ False) hr h.good s0 hm (eq_places S hS).1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl <;> decide) (by decide) (by simp [ep])
  by_cases h0 : m = 0
  · refine s0.segIf (S := w1060.S0) (j := 400) hlift hpl (hr.inB h.good) w1060 ⟨trivial, trivial, trivial⟩ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, trivial⟩ fun s1 hm hpc ↦ ?_
    · exact absurd (cz.symm.trans hcs.1) (by simp [h0])
    have d := D _ (by simp) s1 hm
    rw [hpc] at d
    obtain ⟨a1, a2, a3, a4⟩ := all _ (by simp) s1 hm
    exact none' s1 h0 d a1 a2 a3 a4
  · refine s0.segIf (S := w1060.S1) (j := 1115) hlift hpl (hr.inB h.good) w1060 ⟨trivial, trivial, trivial⟩ ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ ?_
    · exact absurd (cz.symm.trans hcs.1) (by simp [h0])
    have d := D _ (by simp) s1 hm
    rw [hpc] at d
    obtain ⟨a1, a2, a3, a4⟩ := all _ (by simp) s1 hm
    exact some' s1 (by omega) d a1 a2 a3 a4 (hm.regs .rdi _ rfl) (hm.regs .r14 _ rfl) ((hm.regs .rdx _ rfl).trans (fw_eval (o := 224) h hr fv (by decide)))

/-- **The accumulators are stored**, and the next block or the next task follows. -/
theorem store_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (h : AtF x k 781 st) {kk nb w : Nat} {sl a10 a13 : BitVec 64}
    (h15 : reg st.data .r15 = sl) (oS : WObj x sl 800) (aS : sl.toNat % 32 = 0) (h8 : reg st.data .r8 = BitVec.ofNat 64 kk) (h10 : reg st.data .r10 = a10) (h13 : reg st.data .r13 = a13)
    (fn : FW x st.data 264 (BitVec.ofNat 64 nb)) (fw : FW x st.data 232 (BitVec.ofNat 64 (192 * w))) (hkk : kk < nb) (hnb : nb < 2 ^ 64) {uA uB : Nat → F192Unreduced}
    (sA : SumF x st.data accA uA) (sB : SumF x st.data accB' uB) (hi : Hi st.data tailV) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if kk + 1 < nb then 835 else 89)) [.rax, .r8, .r10, .r13] [(1544, 1800)] (InRange (off sl 32) 768) st st' →
      reg st'.data .r8 = BitVec.ofNat 64 (kk + 1) → reg st'.data .r10 = off a10 (192 * w) → reg st'.data .r13 = off a13 (192 * w) → SumF x st'.data accA uA → SumF x st'.data accB uB →
      ProdW st'.data.dmem (off sl 32) uA → ProdW st'.data.dmem (off sl 416) uB → Eventually tr R st') : Eventually tr R st := by
  have hr : Rgs x sp (bs1 x sl 800) := h.rgs1 (b := false) rfl (fun h ↦ by cases h) (fun _ ↦ oS)
  let env := sp.env (bs1 x sl 800) st.data
  have s0 : PSt sp (bs1 x sl 800) k 781 st.data tailV (fun _ ↦ 0) [] st := hr.start h.good h.kept h.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) (by
      simp only [sp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.rsp.trans (rsp_ptr x), h15.trans (BitVec.add_zero _).symm⟩) (by
      simp only [sp, List.mem_singleton, forall_eq]
      exact align32 rfl aS) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) hi (fun _ hm ↦ by cases hm)
  have ek : (Sym.bin .add .W64 (.reg .r8) (.lit 1)).eval env = BitVec.ofNat 64 (kk + 1) := by
    show BinOp.apply .add .W64 (reg st.data .r8) 1#64 = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h8, BitVec.ofNat_add]
  have cz := eval_ult (t := .load 0 272 8) ek (fw_eval (o := 264) h hr fn (by decide)) (by omega) hnb
  have cz' : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r8) (.lit 1)) (.load 0 272 8))).eval env = decide (¬ kk + 1 < nb) := by
    simp only [SBool.eval] at cz ⊢
    rw [cz, decide_not]
  have ew : (Sym.load 0 240 8).eval env = BitVec.ofNat 64 (192 * w) := fw_eval (o := 232) h hr fw (by decide)
  obtain ⟨p0, p1, p2, p3, p4⟩ := st_places
  have lA : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accA l c h) = true := by rw [h.fsz]; decide
  have lB : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accB l c h) = true := by rw [h.fsz]; decide
  have lB' : ∀ l < 8, ∀ c < 3, ∀ h, frOk x.fsz (accB' l c h) = true := by rw [h.fsz]; decide
  have hwf := hr.wf h.good h.kept
  have all : ∀ (j : Nat) (s1 : MachineState), Match env w781.S0 s1.data → s1.pc = Host.addrOf (k + j) → (j = if kk + 1 < nb then 835 else 89) → Eventually tr R s1 := by
    intro j s1 hm hpc hj
    have wf1 := s0.wf' hm
    have D := leaf_did (ch := [.rax, .r8, .r10, .r13]) (L := [(1544, 1800)]) (W := InRange (off sl 32) 768) hr h.good s0 hm p0 (by decide) (by decide) (by
      simp only [sp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
      intro _ a n hb u h3 h4
      cases hb
      have := oS.1
      unfold NoWrap at this
      unfold InRange off
      bv_omega)
    rw [hpc, hj] at D
    have rv : ∀ {l l' : Loc}, symAt w781.S0 l = some l'.sym → frOk x.fsz l' = true → sp.at (bs1 x sl 800) s1.data l = rdF x st.data l' := fun h1 h2 ↦
      (s0.sym_eq hm h1).trans (at_rdF hr hwf h2)
    refine cont s1 D ((hm.regs .r8 _ rfl).trans ek) ((hm.regs .r10 _ rfl).trans ?_) ((hm.regs .r13 _ rfl).trans ?_) (fun l hl c hc g ↦ ?_) (fun l hl c hc g ↦ ?_) (fun l hl c hc g ↦ ?_) fun l hl c hc g ↦ ?_
    · show BinOp.apply .add .W64 ((Sym.load 0 240 8).eval env) (reg st.data .r10) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ew, h10]
      exact BitVec.add_comm ..
    · show BinOp.apply .add .W64 ((Sym.load 0 240 8).eval env) (reg st.data .r13) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ew, h13]
      exact BitVec.add_comm ..
    · rw [← at_rdF hr wf1 (lA l hl c hc g), rv (p3 l hl c hc g) (lA l hl c hc g)]
      exact sA l hl c hc g
    · rw [← at_rdF hr wf1 (lB l hl c hc g), rv (p4 l hl c hc g) (lB' l hl c hc g)]
      exact sB l hl c hc g
    · exact wAt_of_at (p := sp) (bs := bs1 x sl 800) (r := 1) (n := 800) wf1 rfl ((rv (p1 l hl c hc g) (lA l hl c hc g)).trans (sA l hl c hc g)) (by have := prodO_le hl hc g; omega)
    · exact wAt_of_at (p := sp) (bs := bs1 x sl 800) (r := 1) (n := 800) wf1 rfl ((rv (p2 l hl c hc g) (lB' l hl c hc g)).trans (sB l hl c hc g)) (by have := prodO_le hl hc g; omega)
  by_cases h0 : kk + 1 < nb
  · refine s0.segIf (S := w781.S0) (j := 835) hlift hpl (hr.inB h.good) w781 ⟨trivial, trivial, trivial⟩ ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s1 hm hpc ↦ all 835 s1 hm hpc (by simp [h0])
    exact absurd (cz'.symm.trans hcs.1) (by simp [h0])
  · refine s0.segIf (S := w781.S0) (j := 89) hlift hpl (hr.inB h.good) w781 ⟨trivial, trivial, trivial⟩ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, trivial⟩ fun s1 hm hpc ↦ all 89 s1 hm hpc (by simp [h0])
    exact absurd (cz'.symm.trans hcs.1) (by simp [h0])

end

end ProverAsm.Bus.X64.Table.Fold
