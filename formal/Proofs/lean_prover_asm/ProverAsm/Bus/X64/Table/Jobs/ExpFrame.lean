module

public import ProverAsm.Bus.X64.Table.Jobs.ExpTask
import Elf.X64.Sym.Lemmas
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: the aligned frame in the claim's stack

The prologue aligns RSP to 32 bytes, so its frame's place depends on the caller's RSP. `vcx` is the frame as a stretch's: its "entry" is the machine whose RSP is `vsp m`, 8 bytes below the aligned
address. The saved registers lie above it, in the real entry's 56 bytes `rcx48`; `Top` says that they are there, and the stretches in `vcx` keep them (`Top.did`).
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (rgs_of)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- RSP as if the aligned frame had been entered by a call. -/
def vsp (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& 18446744073709551584#64) - 8#64

/-- A claim entered at `m` with `S` bytes of stack: the bytes `R` that it reads, `W` that it writes. -/
structure Ce where
  m : MachineData
  S : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop

/-- The aligned frame as a stretch's, from the memory `d` on, with the blocks' bytes `B`. -/
def Ce.v (c : Ce) (B : BitVec 64 → Prop) (d : DataMem) : Cx :=
  { m0 := { c.m with regs := c.m.regs.set64 .rsp (vsp c.m), dmem := d }, S := c.S - 80, fsz := 1912, R := c.R, O := fun q ↦ c.W q ∨ B q }

/-- The entry's own frame: the six saved registers and the return address. -/
def Ce.e (c : Ce) (d : DataMem) : Cx := { m0 := { c.m with dmem := d }, S := c.S, fsz := 48, R := c.R, O := c.W }

/-- What holds of a claim's bytes in the memory `d`. -/
structure Ce.Ok (c : Ce) (B : BitVec 64 → Prop) (d : DataMem) : Prop where
  stk : StackOk c.m c.S
  al : (rspOf c.m).toNat % 16 = 8
  room : 2008 ≤ c.S
  df : c.m.df = false
  map : ∀ q, scratchRet c.m c.S q → (d.get? q).isSome
  reads : ∀ q, c.R q → (d.get? q).isSome ∧ ¬ scratchRet c.m c.S q ∧ ¬ (c.W q ∨ B q)
  owns : ∀ q, c.W q ∨ B q → (d.get? q).isSome ∧ ¬ scratchRet c.m c.S q

def savedX : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

/-- **The caller's registers are in the entry's frame**, and RBP points there. -/
structure Ce.Top (c : Ce) (d : MachineData) : Prop where
  rbp : reg d .rbp = rspOf c.m - 8#64
  regs : ∀ q ∈ savedX, word d.dmem (rspOf c.m - 48#64 + BitVec.ofNat 64 q.2) = reg c.m q.1
  ret : word d.dmem (rspOf c.m - 48#64 + 48#64) = word c.m.dmem (rspOf c.m)

/-- The prologue up to the call: the saved registers' region, and the environment. -/
def xp : Ph where
  sizes := [56, 16]
  ro := [1]
  regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
  lim := [(0, 0, 48)]
def xpR : List (Reg64 × Sym) := [(.rsp, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1888)), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r12, .reg .rdx), (.r14, .load 1 0 8), (.r15, .reg .rsi), (.rdi, .label workerIdTlsIndexLabel)]
def proOk : Bool := goesX Closure6Closure0Closure1.code xp [] [] [] [15] 0 15 [.rsp, .rbp, .rbx, .r12, .r14, .r15, .rdi] xpR (savedX.map fun q ↦ (.mem 0 q.2, .reg q.1)) [] [] []

/-- The epilogue. -/
def xq : Ph where
  sizes := [56]
  ro := []
  regs := [(.rbp, .ptr 0 40)]
  lim := []
def epiOk : Bool := match run Closure6Closure0Closure1.code (jumpTable Closure6Closure0Closure1.code) [0] 1357 (xq.S []) with
  | some [⟨[], S, .ret a⟩] => decide (a = .load 0 48 8) && savedX.all (fun q ↦ decide (S.reg q.1 = some (.load 0 q.2 8))) && decide (S.reg .rsp = some (.ptr 0 56)) && writesWithin S []
  | _ => false

end

public section

theorem proEpi_ok : (proOk && epiOk) = true := by decide +kernel

/-- The mask of the alignment clears five bits. -/
theorem and_align (z : BitVec 64) : z &&& 18446744073709551584#64 = z >>> 5 <<< 5 := by
  have hM : ∀ i < 64, (18446744073709551584#64).getLsbD i = decide (5 ≤ i) := by decide
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  rw [BitVec.getLsbD_and, hM i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : 5 ≤ i
  · simp [h, hi, show ¬ i < 5 by omega, show 5 + (i - 5) = i by omega]
  · simp [h, show i < 5 by omega]

theorem rsp_set (m : MachineData) (v : BitVec 64) (d : DataMem) : rspOf { m with regs := m.regs.set64 .rsp v, dmem := d } = v := by
  show (m.regs.set64 .rsp v).get64 .rsp = v
  rw [get64_set64_self]

section
variable {c : Ce} {B : BitVec 64 → Prop} {d : DataMem}

/-- Where the frame is, as numbers. -/
theorem Ce.Ok.nums (h : c.Ok B d) : ∃ r : Nat, (r = 8 ∨ r = 24) ∧ (vsp c.m).toNat + 56 + r = (rspOf c.m).toNat ∧ ((vsp c.m).toNat + 8) % 32 = 0 ∧ c.S ≤ (rspOf c.m).toNat ∧ (rspOf c.m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := h.stk.1; have h2 := h.stk.2.1; have h3 := h.al; have h4 := h.room
  have e1 : (rspOf c.m - 48#64).toNat = (rspOf c.m).toNat - 48 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 48 ≤ _; omega)
  have e2 : ((rspOf c.m - 48#64) &&& 18446744073709551584#64).toNat = (rspOf c.m).toNat - 48 - ((rspOf c.m).toNat - 48) % 32 := by
    generalize hz : rspOf c.m - 48#64 = z at e1
    have h6 := z.isLt
    rw [and_align z, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← e1]
    omega
  have e3 : (vsp c.m).toNat = (rspOf c.m).toNat - 48 - ((rspOf c.m).toNat - 48) % 32 - 8 := by
    unfold vsp
    rw [← e2]
    exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 8 ≤ _; rw [e2]; omega)
  exact ⟨((rspOf c.m).toNat - 48) % 32, by omega, by omega, by omega, h1, h2⟩

/-- The frame's stack is the claim's. -/
theorem Ce.Ok.sub (h : c.Ok B d) {q : BitVec 64} (hq : scratchRet (c.v B d).m0 (c.S - 80) q) : scratchRet c.m c.S q ∧ q.toNat < (rspOf c.m).toNat - 48 := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h.nums
  have h5 := h.room
  have e : rspOf (c.v B d).m0 = vsp c.m := rsp_set _ _ _
  have := (ProverX64V3Clmul.KeccakGkr.scratchRet_iff (m := (c.v B d).m0) (S := c.S - 80) (p := q) (by rw [e]; omega) (by rw [e]; omega)).1 hq
  rw [e] at this
  exact ⟨(ProverX64V3Clmul.KeccakGkr.scratchRet_iff h3 h4).2 (by omega), by omega⟩

theorem Ce.Ok.good (h : c.Ok B d) : Good (c.v B d) := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h.nums
  have h5 := h.room
  have e : rspOf (c.v B d).m0 = vsp c.m := rsp_set _ _ _
  refine ⟨⟨by rw [e]; show c.S - 80 ≤ _; omega, by rw [e]; omega, fun i hi ↦ ?_⟩, by rw [e]; omega, by show 1912 ≤ c.S - 80; omega, h.df, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · refine h.map _ (h.sub ?_).1
    exact inRange_ofNat hi (by have : c.S - 80 + 8 ≤ 2 ^ 64 := by omega
                               exact this)
  · obtain ⟨a, b, c'⟩ := h.reads q hq
    exact ⟨a, fun h' ↦ b (h.sub h').1, c'⟩
  · obtain ⟨a, b⟩ := h.owns q hq
    exact ⟨a, fun h' ↦ b (h.sub h').1⟩

/-- The start of a stretch in the aligned frame. -/
theorem Ce.Ok.atX [Host] (h : c.Ok B d) {k i : Nat} {st : MachineState} (hd : st.data.dmem = d) (hpc : st.pc = Host.addrOf (k + i)) (hsp : rspOf st.data = vsp c.m - 1880#64) : AtX (c.v B d) k i st := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h.nums
  have h5 := h.room
  have e : rspOf (c.v B d).m0 = vsp c.m := rsp_set _ _ _
  refine ⟨h.good, rfl, ?_, by rw [hd]; exact Kept.refl _, hpc, by rw [e]; exact hsp⟩
  rw [e, show (vsp c.m - 1912#64).toNat = (vsp c.m).toNat - 1912 from ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1912 ≤ _; omega)]
  omega

/-- A byte of the entry's frame. -/
theorem Ce.Ok.topB (h : c.Ok B d) {o : Nat} (ho : o < 56) : (rspOf c.m - 48#64 + BitVec.ofNat 64 o).toNat = (rspOf c.m).toNat - 48 + o := by
  have h1 := h.stk.1; have h2 := h.stk.2.1; have h4 := h.room
  have e1 : (rspOf c.m - 48#64).toNat = (rspOf c.m).toNat - 48 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 48 ≤ _; omega)
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e1]

theorem Ce.Top.congr (h : c.Ok B d) {s s' : MachineData} (t : c.Top s) (hb : reg s' .rbp = reg s .rbp) (hm : ∀ q : BitVec 64, (rspOf c.m).toNat - 48 ≤ q.toNat → q.toNat < (rspOf c.m).toNat + 8 → s'.dmem.get? q = s.dmem.get? q) : c.Top s' := by
  have w : ∀ o, o + 8 ≤ 56 → word s'.dmem (rspOf c.m - 48#64 + BitVec.ofNat 64 o) = word s.dmem (rspOf c.m - 48#64 + BitVec.ofNat 64 o) := fun o ho ↦ by
    unfold word
    rw [loadInt_congr fun i hi ↦ ?_]
    have e := h.topB (o := o + i) (by omega)
    have h1 := h.stk.1; have h4 := h.room
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega) (by omega)
  exact ⟨hb.trans t.rbp, fun q hq ↦ (w q.2 ((show ∀ q ∈ savedX, q.2 + 8 ≤ 56 by decide) q hq)).trans (t.regs q hq), (w 48 (by decide)).trans t.ret⟩

/-- **A stretch in the aligned frame keeps them.** -/
theorem Ce.Top.did (h : c.Ok B d) {s s' : MachineState} (t : c.Top s.data) {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {V : BitVec 64 → Prop} (D : Did (c.v B d) pc ch L V s s') (hch : Reg64.rbp ∉ ch) (hL : ∀ q ∈ L, q.2 ≤ 1920)
    (hV : ∀ a, V a → (c.v B d).O a ∨ Low (c.v B d) a) : c.Top s'.data := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h.nums
  have e : rspOf (c.v B d).m0 = vsp c.m := rsp_set _ _ _
  refine t.congr h (D.regs _ hch) fun q h5 h6 ↦ D.same q fun hn ↦ ?_
  rcases hn with hn | ⟨z, hz, hn⟩
  · rcases hV q hn with hn | hn
    · exact (h.owns q hn).2 ((ProverX64V3Clmul.KeccakGkr.scratchRet_iff h3 h4).2 (by have := h.room; omega))
    · have := hn.2
      rw [e] at this
      omega
  · unfold FrR at hn
    rw [e] at hn
    have h7 := hL z hz
    have h8 : (c.v B d).fsz = 1912 := rfl
    rw [h8] at hn
    have h9 := h.room
    omega
end

variable [Host] {c : Ce} {B : BitVec 64 → Prop} {d : DataMem} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- **The prologue.** -/
theorem prologue (h : c.Ok (fun _ ↦ False) c.m.dmem) (hlift : ∀ s P, step1Acc (c.e c.m.dmem).Rd (c.e c.m.dmem).Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {data view : BitVec 64} (hdi : reg c.m .rdi = data) (oD : Obj (c.e c.m.dmem) data 16)
    (d0 : WAt c.m.dmem data 0 view) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + 15) → rspOf st'.data = vsp c.m - 1880#64 → c.Top st'.data → st'.data.df = false → Kept c.m.dmem st'.data.dmem → SameOutside c.m.dmem st'.data.dmem (scratch c.m c.S) → reg st'.data .rbx = data → reg st'.data .r12 = reg c.m .rdx →
      reg st'.data .r14 = view → reg st'.data .r15 = reg c.m .rsi → reg st'.data .rdi = addrOf workerIdTlsIndexLabel → Eventually tr R st') : Eventually tr R ⟨c.m, Host.addrOf (k + 0)⟩ := by
  have h1 := h.stk.1; have h2 := h.stk.2.1; have h3 := h.room
  let x := c.e c.m.dmem
  have hg : Good x := ⟨h.stk, h.al, by show 48 ≤ c.S; omega, h.df, fun q hq ↦ by obtain ⟨a, b, c'⟩ := h.reads q hq; exact ⟨a, b, fun h ↦ c' (.inl h)⟩, fun q hq ↦ h.owns q (.inl hq)⟩
  let rest : List (BitVec 64 × Nat) := [(data, 16)]
  have hr : Rgs x xp ((rspOf x.m0 - BitVec.ofNat 64 48, 48 + 8) :: rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xp) (rest := rest) rfl (by simp only [rest, List.mem_singleton, forall_eq]; exact oD)
    exact rgs_of (F := 48) rfl a b c
  have hwf := hr.wf hg (d := c.m) (Kept.refl _)
  have s0 : PSt xp ((rspOf x.m0 - BitVec.ofNat 64 48, 48 + 8) :: rest) k 0 c.m [] (fun _ ↦ 0) [] ⟨c.m, Host.addrOf (k + 0)⟩ := by
    refine hr.start (st := ⟨c.m, Host.addrOf (k + 0)⟩) hg (Kept.refl _) rfl ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    simp only [xp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, hdi.trans (BitVec.add_zero _).symm⟩
    show rspOf c.m = rspOf c.m - 48#64 + 48#64
    bv_omega
  have ok := proEpi_ok
  rw [Bool.and_eq_true] at ok
  refine PSt.toX (vc := []) (L := [(0, 48)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) ok.1 (by simp) (by simp [xp]) (by simp [xp]) fun s1 D1 r1 m1 _ _ ↦ ?_
  have wf1 := hr.wf hg (d := s1.data) D1.kept
  have bse : (xp.env ((rspOf x.m0 - BitVec.ofNat 64 48, 48 + 8) :: rest) c.m).base 0 = rspOf c.m - 48#64 := rfl
  refine cont s1 D1.pc ((r1 (.rsp, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1888)) (by simp [xpR])).trans ?_) ⟨(r1 (.rbp, .ptr 0 40) (by simp [xpR])).trans ?_, fun q hq ↦ ?_, ?_⟩ (D1.df.trans h.df) D1.kept
    (D1.same.mono fun a ha ↦ ?_) ((r1 (.rbx, .ptr 1 0) (by simp [xpR])).trans (BitVec.add_zero _)) (r1 (.r12, .reg .rdx) (by simp [xpR])) ((r1 (.r14, .load 1 0 8) (by simp [xpR])).trans (rd_load hwf (r := 1) (n := 16) rfl oD (fun _ _ ↦ rfl) d0 (by decide)))
    (r1 (.r15, .reg .rsi) (by simp [xpR])) (r1 (.rdi, .label workerIdTlsIndexLabel) (by simp [xpR]))
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, bse]
    unfold vsp
    rw [show rspOf c.m - 48#64 + BitVec.ofInt 64 0 = rspOf c.m - 48#64 from BitVec.add_zero _]
    show (rspOf c.m - 48#64 &&& 18446744073709551584#64) - 1888#64 = _
    generalize rspOf c.m - 48#64 &&& 18446744073709551584#64 = z
    bv_omega
  · show rspOf c.m - 48#64 + 40#64 = _
    bv_omega
  · have h5 := m1 (.mem 0 q.2, .reg q.1) (List.mem_map.2 ⟨q, hq, rfl⟩)
    exact (at_rdF hr wf1 (l := .mem 0 q.2) (by
      simp only [frOk, Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]
      exact (show ∀ q ∈ savedX, q.2 + 8 ≤ 56 by decide) q hq)).symm.trans h5
  · rw [show rspOf c.m - 48#64 + 48#64 = rspOf c.m by bv_omega]
    unfold word
    rw [loadInt_congr fun i hi ↦ D1.same _ fun hn ↦ ?_]
    have e : (rspOf c.m + BitVec.ofNat 64 i).toNat = (rspOf c.m).toNat + i := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rcases hn with hn | ⟨z, hz, hn⟩
    · exact hn
    · obtain rfl := List.mem_singleton.1 hz
      have hn : (rspOf c.m).toNat - 48 + 0 ≤ _ ∧ _ < (rspOf c.m).toNat - 48 + 48 := hn
      omega
  · rcases ha with ha | ⟨z, hz, ha⟩
    · exact ha.elim
    · obtain rfl := List.mem_singleton.1 hz
      have ha : (rspOf c.m).toNat - 48 + 0 ≤ a.toNat ∧ a.toNat < (rspOf c.m).toNat - 48 + 48 := ha
      exact (ProverX64V3Clmul.KeccakGkr.scratch_iff h1).2 (by omega)

/-- **The epilogue.** -/
theorem epilogue (h : c.Ok B d) (hlift : ∀ s P, step1Acc (c.e d).Rd (c.e d).Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (hpc : st.pc = Host.addrOf (k + 1357)) (hk : Kept d st.data.dmem) (t : c.Top st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf c.m → rspOf st'.data = rspOf c.m + 8#64 → (∀ r, calleeSaved r = true → reg st'.data r = reg c.m r) → st'.data.df = st.data.df → (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) → Eventually tr R st') : Eventually tr R st := by
  have h1 := h.stk.1; have h2 := h.stk.2.1; have h3 := h.room
  let x := c.e d
  have hg : Good x := ⟨⟨h1, h2, fun i hi ↦ h.map _ (inRange_ofNat hi (by omega))⟩, h.al, by show 48 ≤ c.S; omega, h.df, fun q hq ↦ by obtain ⟨a, b, c'⟩ := h.reads q hq; exact ⟨a, b, fun h ↦ c' (.inl h)⟩, fun q hq ↦ h.owns q (.inl hq)⟩
  have hr : Rgs x xq [(rspOf x.m0 - 48#64, 56)] := rgs_of (F := 48) (rest := []) rfl (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
  have hwf := hr.wf hg hk
  have s0 : PSt xq [(rspOf x.m0 - 48#64, 56)] k 1357 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg hk hpc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    simp only [xq, List.mem_singleton, forall_eq]
    refine t.rbp.trans ?_
    show _ = rspOf c.m - 48#64 + 40#64
    bv_omega
  have rd : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval (xq.env [(rspOf x.m0 - 48#64, 56)] st.data) = word st.data.dmem (rspOf c.m - 48#64 + BitVec.ofNat 64 o) := fun o ho ↦
    at_rdF hr hwf (l := .mem 0 o) (by simp only [frOk, Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]; exact ho)
  have ok := proEpi_ok
  rw [Bool.and_eq_true] at ok
  have ok := ok.2
  unfold epiOk at ok
  split at ok
  · rename_i S a hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨rfl, o1⟩, o2⟩, o3⟩ := ok
    refine s0.walk hlift hpl (hr.inB hg) hw ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hp⟩ ↦ ?_, trivial⟩
    refine cont s1 (hp.trans ?_) ((hm.regs .rsp _ o2).trans ?_) (fun r hr' ↦ ?_) hm.df fun a ↦ hm.sameOutside_within s0.wf (lim := []) o3 a (by rintro ⟨q, hq, -⟩; cases hq)
    · rw [retOf_eq_word]
      exact congrArg Int64.ofBitVec ((rd 48 (by decide)).trans t.ret)
    · show rspOf c.m - 48#64 + 56#64 = _
      bv_omega
    · have hq : ∃ q ∈ savedX, q.1 = r := by
        have := calleeSaved_mem hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [savedX]
      obtain ⟨q, hq, rfl⟩ := hq
      exact (hm.regs _ _ (o1 q hq)).trans ((rd q.2 ((show ∀ q ∈ savedX, q.2 + 8 ≤ 56 by decide) q hq)).trans (t.regs q hq))
  · cases ok

end

end ProverAsm.Bus.X64.Table.Exp
