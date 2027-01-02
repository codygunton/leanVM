module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Env
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the start of a task (x86-64)

`TOk`: a claim of this closure. `TaskSt`: at the head of the task `t` (64). `tdiv_go`: the task divided into its segment and its group. `start_go`: to the head of the blocks loop
(123): the task writes `n` rows, `2` or `4`, of `n / 2` blocks (`BlkSt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **A claim of this closure**: the claim with this write, its frame, and what refutes the panics. -/
structure TOk [Kraken.Labels] (x : Cx) (P : PassModel) (W : TableModel) (T : TableEnv) (slots dst : BitVec 64) : Prop extends x.Ok (TableInv x.E T W) where
  hL : x.L = tableLay slots dst
  hM : x.M = W.pass P
  hR : x.WRd = TableRd x.E T W
  hF : x.F = 1416
  hB : x.B = (x.V &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1416
  al : x.B.toNat % 32 = 24
  rounds : P.segments ≤ W.rounds.length
  even : 2 ∣ P.live ∧ 2 ∣ P.group
  blocks : ∀ s < P.segments, ∀ g, 2 * g < P.live → WitLayer.HasBlock W.V (W.rounds.getD s 0) g

/-- RBP in the body: where the prologue pushed it. -/
def Cx.fp (x : Cx) : BitVec 64 := x.V + 40#64

/-- The locals' words that the whole task loop keeps, at the task `t`. -/
def lLoop (x : Cx) (a : BitVec 64) (t : Nat) : List (Nat × BitVec 64) :=
  [(32, BitVec.ofNat 64 t), (8, BitVec.ofNat 64 (4800 * x.M.group)), (16, a), (40, x.E.fold), (48, BitVec.ofNat 64 x.c.stop), (104, sumsAddr x.L x.c.worker), (112, x.E.tasksP)]

/-- A place in the body: the frame's registers, and the memory with the words `l`, for the task `t`. -/
structure At [Kraken.Labels] (x : Cx) (a : BitVec 64) (l : List (Nat × BitVec 64)) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  rbp : reg m .rbp = Cx.fp x
  body : Body x a l v t m.dmem

/-- **At the head of the task `t`**, the sums `v`. -/
structure TaskSt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends At x a (lLoop x a t) v t m where
  rbx : reg m .rbx = x.E.fold

/-- With the task divided: its segment in R15, its group's number in RSI. -/
structure TaskDiv [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends TaskSt x a v t m where
  r15 : reg m .r15 = BitVec.ofNat 64 (x.M.seg t)
  rsi : reg m .rsi = BitVec.ofNat 64 (t % x.M.tasks)

/-- The locals' words once the task's rows are counted. -/
def lNum (x : Cx) (a : BitVec 64) (t : Nat) : List (Nat × BitVec 64) := [(128, x.E.liveP), (56, x.E.groupF), (64, BitVec.ofNat 64 (x.M.r0 t))] ++ lLoop x a t

/-- **The task's rows counted** (100): in RAX. -/
structure TaskNum [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends At x a (lNum x a t) v t m where
  rbx : reg m .rbx = x.E.fold
  r15 : reg m .r15 = BitVec.ofNat 64 (x.M.seg t)
  rsi : reg m .rsi = BitVec.ofNat 64 (t % x.M.tasks)
  rax : reg m .rax = BitVec.ofNat 64 (x.M.n t)

/-- The locals' words in the blocks loop. -/
def lBlk (x : Cx) (T : TableEnv) (a : BitVec 64) (t : Nat) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 (x.M.n t)), (64, BitVec.ofNat 64 (x.M.r0 t / 2)), (120, BitVec.ofNat 64 (t % x.M.tasks)), (136, T.layer), (144, a + BitVec.ofNat 64 (76800 * (x.M.n t / 2))),
    (152, BitVec.ofNat 64 (x.M.seg t)), (160, T.build), (128, x.E.liveP), (56, x.E.groupF)] ++ lLoop x a t

/-- In block `g` of the task `t`: the rows of the blocks before it are in the buffer. -/
structure InBlk [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends At x a (lBlk x T a t) v t m where
  buf : BufRows x a t (2 * g) m.dmem
  rbx : reg m .rbx = a + BitVec.ofNat 64 (76800 * g)
  r14 : reg m .r14 = BitVec.ofNat 64 g

/-- **At the head of block `g`** of the task `t`. -/
structure BlkSt [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends InBlk x T a v t g m where
  r15 : reg m .r15 = BitVec.ofNat 64 (x.M.seg t)
  rcx : reg m .rcx = T.layer

/-- The walk's last writes to the locals have the values `ws`. -/
def putOk (S : SState) (ws : List (Nat × Sym)) : Bool :=
  ws.all fun w ↦ decide (w.1 + 8 ≤ 1416) && (List.range 8).all fun i ↦ decide (findWrite 0 (w.1 + i) S.mem = some (w.2, i))

/-- The values written are `vs`. -/
def Puts [Kraken.Labels] (E : Env) : List (Nat × Sym) → List (Nat × BitVec 64) → Prop
  | [], [] => True
  | w :: ws, v :: vs => w.1 = v.1 ∧ w.2.eval E = v.2 ∧ Puts E ws vs
  | _, _ => False

/-- A leaf of a walk that keeps RSP and RBP, and the registers `L`. -/
def bodyOk (S : SState) (L : List Reg64) : Bool := decide (S.reg .rsp = some (.ptr 0 8)) && stays S (.rbp :: L)

end

sym_walk w64 := run ProverSumsClosure1.code claimJt cuts 64 s64
sym_walk w77 := run ProverSumsClosure1.code claimJt cuts 77 frS
sym_walk w85 := run ProverSumsClosure1.code claimJt cuts 85 frS
sym_walk w87 := run ProverSumsClosure1.code claimJt cuts 87 s87
sym_walk w100 := run ProverSumsClosure1.code claimJt cuts 100 s100

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {l l' : List (Nat × BitVec 64)}
  {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **More words of the locals**, as a walk wrote them. -/
theorem put_words (hx : TOk x P W T slots dst) {p : Option (BitVec 64)} {d : DataMem} {m m' : MachineData} (h : Mem x p l d) (hd : d = m'.dmem) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} {S : SState} (hm : Match (wenv m ((x.B, x.F) :: rs) ro ret) S m') {ws : List (Nat × Sym)}
    {vs : List (Nat × BitVec 64)} (hw : putOk S ws = true) (he : Puts (wenv m ((x.B, x.F) :: rs) ro ret) ws vs) : Mem x p (vs ++ l) d := by
  subst hd
  induction ws generalizing vs with
  | nil =>
    cases vs with
    | nil => exact h
    | cons => exact he.elim
  | cons w ws ih =>
    cases vs with
    | nil => exact he.elim
    | cons u vs =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hw
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h1
      have e1 : w.1 = u.1 := he.1
      refine (ih h2 he.2.2).cons (LibcWitness.wordAt_of_write hm (r := 0) (b := x.B) (sz := x.F) rfl (by rw [hx.hF, ← e1]; exact of_decide_eq_true h3)
        (v := w.2) (fun i hi ↦ by rw [← e1]; exact of_decide_eq_true (List.all_eq_true.1 h4 i (List.mem_range.2 hi))) ?_)
      rw [he.2.1]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-- **A place in the body after a walk** that writes nothing. -/
theorem At.still (hx : TOk x P W T slots dst) (ht : t ≤ x.c.stop) {m m' : MachineData} (h : At x a l v t m) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hwf : (wenv m ((x.B, x.F) :: rs) ro ret).WFRo) {S : SState} (hm : Match (wenv m ((x.B, x.F) :: rs) ro ret) S m') (hl : writesWithin S [] = true) {L : List Reg64}
    (hL : bodyOk S L = true) : At x a l v t m' ∧ (∀ q, m'.dmem.get? q = m.dmem.get? q) ∧ ∀ r ∈ L, reg m' r = reg m r := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hL
  have hs := stays_at hm h2
  have q := quiet hwf hm hl
  exact ⟨⟨hm.regs .rsp _ (of_decide_eq_true h1), hm.df.trans h.df, (hs _ List.mem_cons_self).trans h.rbp, h.body.same hx.toOk ht q⟩, q, fun r hr ↦ hs r (List.mem_cons_of_mem _ hr)⟩

theorem frM (hx : TOk x P W T slots dst) {m : MachineData} (h : rspOf m = x.B + 8#64) {ret : BitVec 64} : Match (wenv m [(x.B, x.F)] [] ret) frS m :=
  match_ofMachine_ro (ro := []) ⟨hx.hF.symm, trivial⟩ ⟨h, trivial⟩ trivial trivial trivial

theorem At.win (hx : TOk x P W T slots dst) (hb : Buf x bs a) {m : MachineData} (h : At x a l v t m) : Win (x.rd bs) (x.wr bs) m.dmem [(x.B, x.F)] [] :=
  h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl

/-- **The numbers of a task of the table**: two or four rows, an even first row, and its blocks. -/
theorem TOk.task (hx : TOk x P W T slots dst) (ht : t < x.c.stop) : (x.M.n t = 2 ∨ x.M.n t = 4) ∧ (x.M.group = 2 ∨ x.M.group = 4) ∧ x.M.n t ≤ x.M.group ∧ 2 ∣ x.M.r0 t ∧
    x.M.r0 t < 2 ^ 64 ∧ x.M.seg t < W.rounds.length ∧ ∀ g, 2 * g < x.M.n t → WitLayer.HasBlock W.V (W.rounds.getD (x.M.seg t) 0) (x.M.r0 t / 2 + g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.toOk.task ht
  have hg := hx.inp.group
  have hM := hx.hM
  obtain ⟨e1, e2⟩ := hx.even
  have e1 : 2 ∣ x.M.live := by rw [hM]; exact e1
  have e2 : 2 ∣ x.M.group := by rw [hM]; exact e2
  have e3 : 2 ∣ x.M.r0 t := Nat.dvd_mul_right_of_dvd e2 _
  have en : x.M.n t = min (x.M.live - x.M.r0 t) x.M.group := rfl
  have hs : x.M.segments = P.segments := by rw [hM]; rfl
  have hl : x.M.live = P.live := by rw [hM]; rfl
  refine ⟨by omega, by omega, h5, e3, by omega, by have := hx.rounds; omega, fun g hg' ↦ hx.blocks _ (by omega) _ (by omega)⟩

/-- The write's words in the claim's memory. -/
theorem TOk.inv (hx : TOk x P W T slots dst) : TableInv x.E T W x.e := hx.inp.write

theorem TOk.wr_rd (hx : TOk x P W T slots dst) {q : BitVec 64} (h : TableRd x.E T W q) : PassRd x.E x.R x.WRd q := by
  rw [hx.hR]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))))))

theorem TOk.writeR (hx : TOk x P W T slots dst) : FixR x x.E.write 16 [(0, T.build.toNat), (8, T.layer.toNat)] :=
  hx.toOk.fixR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ hx.wr_rd (.inl h)) (by simp) ⟨at0 hx.inv.1, hx.inv.2.1, trivial⟩

theorem TOk.buildR (hx : TOk x P W T slots dst) : FixR x T.build 8 [(0, T.rowMaps.toNat)] :=
  hx.toOk.fixR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ hx.wr_rd (.inr (.inr (.inl h)))) (by simp) ⟨at0 hx.inv.2.2.2.2.1, trivial⟩

theorem TOk.layerR (hx : TOk x P W T slots dst) : FixR x T.layer 32 [(8, T.rounds.toNat), (16, W.rounds.length), (24, T.wit.toNat)] :=
  hx.toOk.fixR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ hx.wr_rd (.inr (.inr (.inr (.inl h))))) (by simp)
    ⟨hx.inv.2.2.2.2.2.1, hx.inv.2.2.2.2.2.2.1, hx.inv.2.2.2.2.2.2.2.1, trivial⟩

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **The task's division.** -/
theorem tdiv_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64))
    (h : TaskSt x a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 87) ∧ TaskDiv x a v t s.data) st := by
  obtain ⟨-, -, -, -, -, n1, n2, -, n3⟩ := hx.toOk.task ht
  have hlt : t < 2 ^ 64 := by have := hx.toOk.task_lt ht; omega
  have hle := Nat.le_of_lt ht
  obtain ⟨R1, e1⟩ := hx.toOk.tasksR (some a)
  obtain ⟨w1, -⟩ := e1 _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.tasksP, 8)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.tasksP, 8)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  let E := wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0
  have hE : wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0 = E := rfl
  have hm : Match E s64 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial
    ⟨(h.body.mem.load (v := x.E.tasksP) (by simp [lLoop])).trans (ptr0 _).symm, trivial⟩
  have et : ((Sym.load 0 32 8).eval E).toNat = t := h.body.mem.loadN (by simp [lLoop]) hlt
  have eT : ((Sym.load 1 0 8).eval E).toNat = x.M.tasks := loadN rfl w1
  have vt : (Sym.load 0 32 8).eval E = BitVec.ofNat 64 t := h.body.mem.load (by simp [lLoop])
  have vT : (Sym.load 1 0 8).eval E = BitVec.ofNat 64 x.M.tasks := ld (b := x.E.tasksP) rfl w1
  have keep : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → bodyOk S [.rbx] = true → TaskSt x a v t s.data := fun h1 h2 h3 ↦ by
    obtain ⟨g1, -, g3⟩ := h.toAt.still hx hle W1.wf h1 h2 h3
    exact ⟨g1, (g3 .rbx (by simp)).trans h.rbx⟩
  -- the results to R15 and RSI
  have fin : ∀ {s : MachineState} {i : Nat} {S : SState} {y z : Sym}, TaskSt x a v t s.data → run ProverSumsClosure1.code claimJt cuts i frS = some [⟨[], S, .at 87⟩] →
      s.pc = Host.addrOf (k + i) → writesWithin S [] = true → bodyOk S [.rbx] = true → S.reg .r15 = some z → S.reg .rsi = some y →
      z.eval (wenv s.data [(x.B, x.F)] [] 0) = BitVec.ofNat 64 (t / x.M.tasks) → y.eval (wenv s.data [(x.B, x.F)] [] 0) = BitVec.ofNat 64 (t % x.M.tasks) →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 87) ∧ TaskDiv x a v t s.data) s := fun {s i S y z} hs hw hpc' h1 h2 h3 h4 h5 h6 ↦ by
    have W2 := hs.toAt.win hx hb
    refine W2.walk hx.toOk.lift hp hw (ret := 0) hpc' (frM hx hs.rsp) (by ats) ⟨fun s' ⟨g1, _, g3⟩ ↦ ?_, trivial⟩
    obtain ⟨f1, -, f3⟩ := hs.toAt.still hx hle W2.wf g1 h1 h2
    exact .done _ ⟨g3, ⟨f1, (f3 .rbx (by simp)).trans hs.rbx⟩, (g1.regs .r15 _ h3).trans h5, (g1.regs .rsi _ h4).trans h6⟩
  have post : ∀ {s s' : MachineState}, TaskSt x a v t s.data → (∀ r, r ≠ .rax → r ≠ .rdx → reg s'.data r = reg s.data r) → (∀ q, s'.data.dmem.get? q = s.data.dmem.get? q) →
      s'.data.df = s.data.df → TaskSt x a v t s'.data := fun hs e1 e2 e3 ↦ ⟨⟨(e1 .rsp (by decide) (by decide)).trans hs.rsp, e3.trans hs.df,
        (e1 .rbp (by decide) (by decide)).trans hs.rbp, hs.body.same hx.toOk hle e2⟩, (e1 .rbx (by decide) (by decide)).trans hs.rbx⟩
  refine W1.walk hx.toOk.lift hp w64 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · ev [hE, eT] at c1
    omega
  · ev [hE, eT, et] at c1
    have hs := keep h1 (by decide +kernel) (by decide +kernel)
    have hax : reg s.data .rax = BitVec.ofNat 64 t := (h1.regs .rax (.un .trunc .W32 (.load 0 32 8)) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq (by
      rw [tn_trunc, et, BitVec.toNat_ofNat]; omega))
    refine (div_go hp (.inl rfl) (by decide +kernel) h3 hax ((h1.regs .rcx _ (by decide +kernel)).trans vT) (h1.regs .rdx (.lit 0) (by decide +kernel)) hlt n3 n1
      fun _ ↦ ⟨c1.1.1, c1.1.2⟩).bindR fun s' ⟨p1, e1, e2, e3, e4, e5⟩ ↦ fin (post hs e3 e4 e5) w85 p1 (by decide +kernel) (by decide +kernel)
        (z := .un .trunc .W32 (.reg .rax)) (y := .un .trunc .W32 (.reg .rdx)) (by decide +kernel) (by decide +kernel) ?_ ?_
    all_goals refine BitVec.eq_of_toNat_eq ?_
    · have : ((Sym.reg .rax).eval (wenv s'.data [(x.B, x.F)] [] 0)).toNat = t / x.M.tasks := (congrArg _ e1).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)))
      have hm : t / x.M.tasks ≤ t := Nat.div_le_self _ _
      rw [tn_trunc, this, BitVec.toNat_ofNat]
      omega
    · have : ((Sym.reg .rdx).eval (wenv s'.data [(x.B, x.F)] [] 0)).toNat = t % x.M.tasks := (congrArg _ e2).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)))
      have hm : t % x.M.tasks < x.M.tasks := Nat.mod_lt _ n1
      rw [tn_trunc, this, BitVec.toNat_ofNat]
      omega
  · have hs := keep h1 (by decide +kernel) (by decide +kernel)
    exact (div_go hp (.inr rfl) (by decide +kernel) h3 ((h1.regs .rax _ (by decide +kernel)).trans vt) ((h1.regs .rcx _ (by decide +kernel)).trans vT)
      (h1.regs .rdx (.lit 0) (by decide +kernel)) hlt n3 n1 fun h ↦ absurd h (by decide)).bindR fun s' ⟨p1, e1, e2, e3, e4, e5⟩ ↦
        fin (post hs e3 e4 e5) w77 p1 (by decide +kernel) (by decide +kernel) (z := .reg .rax) (y := .reg .rdx) (by decide +kernel) (by decide +kernel) e1 e2

/-- The words written before the blocks loop, in the two walks. -/
@[expose] def ws87 : List (Nat × Sym) := [(128, .load 1 8 8), (56, .load 1 16 8), (64, .bin .mul .W64 (.load 3 0 8) (.reg .rsi))]

@[expose] def ws100 : List (Nat × Sym) := [(24, .reg .rax), (64, .bin .shr .W64 (.load 0 64 8) (.lit 1)), (120, .reg .rsi), (136, .load 2 8 8),
  (144, .bin .add .W64 (.load 0 16 8) (.bin .mul .W64 (.bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (.bin .mul .W64 (.reg .rax) (.lit 4800))) (.lit 12)) (.lit 76800))),
  (152, .reg .r15), (160, .load 2 0 8)]

/-- **The task's rows counted.** -/
theorem num_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 87))
    (h : TaskDiv x a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 100) ∧ TaskNum x a v t s.data) st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hx.toOk.task ht
  obtain ⟨t1, -, -, -, t5, -, -⟩ := hx.task ht
  have hle := Nat.le_of_lt ht
  obtain ⟨RF, eF⟩ := hx.toOk.foldR (some a)
  obtain ⟨RL, eL⟩ := hx.toOk.liveR (some a)
  obtain ⟨RG, eG⟩ := hx.toOk.groupFR (some a)
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.fold, 80), (x.E.liveP, 8), (x.E.groupF, 8)] [1, 2, 3] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8)]) ⟨hx.toOk.locR, RF, RL, RG, trivial⟩ rfl
  obtain ⟨-, f1, f2, -⟩ := eF _ _ h.body.mem
  obtain ⟨l0, -⟩ := eL _ _ h.body.mem
  obtain ⟨gr0, -⟩ := eG _ _ h.body.mem
  let E := wenv st.data [(x.B, x.F), (x.E.fold, 80), (x.E.liveP, 8), (x.E.groupF, 8)] [1, 2, 3] 0
  have hE : wenv st.data [(x.B, x.F), (x.E.fold, 80), (x.E.liveP, 8), (x.E.groupF, 8)] [1, 2, 3] 0 = E := rfl
  have v8 : (Sym.load 1 8 8).eval E = x.E.liveP := ldW (b := x.E.fold) rfl f1
  have v16 : (Sym.load 1 16 8).eval E = x.E.groupF := ldW (b := x.E.fold) rfl f2
  have hm : Match E s87 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨v8.trans (ptr0 _).symm, v16.trans (ptr0 _).symm, trivial⟩
  have nl : ((Sym.load 2 0 8).eval E).toNat = x.M.live := loadN rfl l0
  have ng : ((Sym.load 3 0 8).eval E).toNat = x.M.group := loadN rfl gr0
  have ns : ((Sym.reg .rsi).eval E).toNat = t % x.M.tasks := (congrArg _ h.rsi).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by
    have := Nat.mod_lt t g6; omega)))
  have nr : ((Sym.bin .mul .W64 (.load 3 0 8) (.reg .rsi)).eval E).toNat = x.M.r0 t := by
    rw [tn_mul, ng, ns]; exact Nat.mod_eq_of_lt t5
  refine W1.walk hx.toOk.lift hp w87 (ret := 0) hpc hm (by ats) ⟨fun s1 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  obtain ⟨b1, -⟩ := h.body.walk hx.toOk hb (l' := lLoop x a t) hle (rs := [(.fix, x.E.fold, 80), (.fix, x.E.liveP, 8), (.fix, x.E.groupF, 8)])
    ⟨hx.toOk.locR, RF, RL, RG, trivial⟩ W1.wf h1 (lim := [(0, 56, 72), (0, 128, 136)]) (by decide +kernel) (by rw [hx.hF]; rfl) (fun _ h ↦ h)
    (by rw [hx.hF]; simp [lLoop]) (fun κ hκ ↦ by cases κ <;> first | rfl | exact absurd rfl hκ)
  have m1 := put_words hx b1.mem rfl h1 (ws := ws87) (vs := [(128, x.E.liveP), (56, x.E.groupF), (64, BitVec.ofNat 64 (x.M.r0 t))])
    (by decide +kernel) ⟨rfl, v8, rfl, v16, rfl, BitVec.eq_of_toNat_eq (by rw [nr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt t5]), trivial⟩
  have st1 := stays_at h1 (L := [.rbp, .r15, .rsi]) (by decide +kernel)
  have hax : (reg s1.data .rax).toNat = x.M.n t := by
    rw [show reg s1.data .rax = _ from h1.regs .rax (.ite (.cmp .ult .W64 (.load 3 0 8) (.bin .sub .W64 (.load 2 0 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rsi))))
      (.load 3 0 8) (.bin .sub .W64 (.load 2 0 8) (.bin .mul .W64 (.load 3 0 8) (.reg .rsi)))) (by decide +kernel)]
    simp only [hE, tn_ite, cv_ult, tn_sub, nr, nl, ng, decide_eq_true_eq]
    unfold PassModel.n
    split <;> omega
  exact .done _ ⟨h3, ⟨h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df, (st1 _ (by simp)).trans h.rbp, m1, b1.slot, b1.tab⟩,
    (h1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (ptr0 _), (st1 _ (by simp)).trans h.r15, (st1 _ (by simp)).trans h.rsi, BitVec.eq_of_toNat_eq (by
      rw [hax, BitVec.toNat_ofNat]; omega)⟩

/-- The values that the code puts in the locals before the first block. -/
theorem blk0_vals (hx : TOk x P W T slots dst) (ht : t < x.c.stop) {m : MachineData} (h : TaskNum x a v t m) :
    Puts (wenv m [(x.B, x.F), (x.E.fold, 80), (x.E.write, 16)] [1, 2] 0) ws100 [(24, BitVec.ofNat 64 (x.M.n t)), (64, BitVec.ofNat 64 (x.M.r0 t / 2)),
      (120, BitVec.ofNat 64 (t % x.M.tasks)), (136, T.layer), (144, a + BitVec.ofNat 64 (76800 * (x.M.n t / 2))), (152, BitVec.ofNat 64 (x.M.seg t)), (160, T.build)] := by
  obtain ⟨t1, -, -, -, t5, -, -⟩ := hx.task ht
  have m1 := h.body.mem
  obtain ⟨w0, w8, -⟩ := (hx.writeR (some a)).2 _ _ m1
  generalize hE2 : wenv m [(x.B, x.F), (x.E.fold, 80), (x.E.write, 16)] [1, 2] 0 = E2
  have na : ((Sym.reg .rax).eval E2).toNat = x.M.n t := by rw [← hE2]; exact (congrArg _ h.rax).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have vb : (Sym.load 2 0 8).eval E2 = T.build := hE2 ▸ ldW (b := x.E.write) rfl w0
  have vl : (Sym.load 2 8 8).eval E2 = T.layer := hE2 ▸ ldW (b := x.E.write) rfl w8
  have va : (Sym.load 0 16 8).eval E2 = a := hE2 ▸ m1.load (by simp [lNum, lLoop])
  have vr : (Sym.bin .shr .W64 (.load 0 64 8) (.lit 1)).eval E2 = BitVec.ofNat 64 (x.M.r0 t / 2) :=
    RowsSums.nv_shr (x := x.M.r0 t) (show (Sym.load 0 64 8).eval E2 = _ from hE2 ▸ m1.load (by simp [lNum])) t5 (by decide)
  have ve : (Sym.bin .add .W64 (.load 0 16 8) (.bin .mul .W64 (.bin .shr .W64 (.bin .mulhi .W64 (.lit 7870610804782742023) (.bin .mul .W64 (.reg .rax) (.lit 4800))) (.lit 12))
      (.lit 76800))).eval E2 = a + BitVec.ofNat 64 (76800 * (x.M.n t / 2)) := by
    have ea : (Sym.reg .rax).eval E2 = BitVec.ofNat 64 (x.M.n t) := BitVec.eq_of_toNat_eq (by rw [na, BitVec.toNat_ofNat]; omega)
    rw [show ∀ p q : Sym, (Sym.bin .add .W64 p q).eval E2 = p.eval E2 + q.eval E2 from fun p q ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], va]
    refine congrArg (a + ·) ?_
    simp only [Sym.eval] at ea ⊢
    rw [ea]
    rcases t1 with e | e <;> rw [e] <;> decide
  exact ⟨rfl, BitVec.eq_of_toNat_eq (by rw [na, BitVec.toNat_ofNat]; omega), rfl, vr, rfl, hE2 ▸ h.rsi, rfl, vl, rfl, ve, rfl, hE2 ▸ h.r15, rfl, vb, trivial⟩

/-- **From the counted task to its first block.** -/
theorem blk0_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {s1 : MachineState} (hpc : s1.pc = Host.addrOf (k + 100))
    (h : TaskNum x a v t s1.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 123) ∧ BlkSt x T a v t 0 s.data) s1 := by
  obtain ⟨-, -, -, g4, g5, -, -, -, -⟩ := hx.toOk.task ht
  obtain ⟨t1, t2, t3, -, -, -, -⟩ := hx.task ht
  have hle := Nat.le_of_lt ht
  obtain ⟨RF, eF⟩ := hx.toOk.foldR (some a)
  obtain ⟨RW, eW⟩ := hx.writeR (some a)
  have m1 := h.body.mem
  obtain ⟨-, -, -, f3, -⟩ := eF _ _ m1
  have W2 : Win (x.rd bs) (x.wr bs) s1.data.dmem [(x.B, x.F), (x.E.fold, 80), (x.E.write, 16)] [1, 2] :=
    m1.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.fix, x.E.write, 16)]) ⟨hx.toOk.locR, RF, RW, trivial⟩ rfl
  let E2 := wenv s1.data [(x.B, x.F), (x.E.fold, 80), (x.E.write, 16)] [1, 2] 0
  have hE2 : wenv s1.data [(x.B, x.F), (x.E.fold, 80), (x.E.write, 16)] [1, 2] 0 = E2 := rfl
  have hm2 : Match E2 s100 s1.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨(show (Sym.load 1 24 8).eval E2 = _ from ldW (b := x.E.fold) rfl f3).trans (ptr0 _).symm, trivial⟩
  have na : ((Sym.reg .rax).eval E2).toNat = x.M.n t := (congrArg _ h.rax).trans ((BitVec.toNat_ofNat _ _).trans (by omega))
  have hg4 : 4800 * x.M.group < 2 ^ 64 := by omega
  have nL : ((Sym.load 0 8 8).eval E2).toNat = 4800 * x.M.group := m1.loadN (by simp [lNum, lLoop]) hg4
  refine W2.walk hx.toOk.lift hp w100 (ret := 0) hpc hm2 (by ats) ⟨fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, fun s ⟨k1, c1, k3⟩ ↦ ?_, trivial⟩
  · ev [hE2, na, nL] at c1
    omega
  · ev [hE2, na, nL] at c1
    omega
  · obtain ⟨b3, -⟩ := h.body.walk hx.toOk hb (l' := [(128, x.E.liveP), (56, x.E.groupF)] ++ lLoop x a t) hle (rs := [(.fix, x.E.fold, 80), (.fix, x.E.write, 16)])
      ⟨hx.toOk.locR, RF, RW, trivial⟩ W2.wf k1 (lim := [(0, 24, 32), (0, 64, 72), (0, 120, 128), (0, 136, 168)]) (by decide +kernel) (by rw [hx.hF]; rfl)
      (fun _ h ↦ (List.Sublist.cons_cons _ (.cons_cons _ (.cons _ (.refl _)))).mem h)
      (by rw [hx.hF]; simp [lLoop]) (fun κ hκ ↦ by cases κ <;> first | rfl | exact absurd rfl hκ)
    have m3 := put_words hx b3.mem rfl k1 (ws := ws100) (by decide +kernel) (blk0_vals hx ht h)
    have st2 := stays_at k1 (L := [.rbp, .r15]) (by decide +kernel)
    refine .done _ ⟨k3, ⟨⟨⟨k1.regs .rsp (.ptr 0 8) (by decide +kernel), k1.df.trans h.df, (st2 _ (by simp)).trans h.rbp,
      m3, b3.slot, b3.tab⟩, fun i hi ↦ absurd hi (by omega), ?_, k1.regs .r14 (.lit 0) (by decide +kernel)⟩, (st2 _ (by simp)).trans h.r15,
      (k1.regs .rcx (.load 2 8 8) (by decide +kernel)).trans (ldW (b := x.E.write) rfl (eW _ _ m1).2.1)⟩⟩
    exact (k1.regs .rbx (.load 0 16 8) (by decide +kernel)).trans ((m1.load (v := a) (by simp [lNum, lLoop])).trans (BitVec.add_zero _).symm)


/-- **From the divided task to its first block.** -/
theorem start_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 87))
    (h : TaskDiv x a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 123) ∧ BlkSt x T a v t 0 s.data) st :=
  (num_go hx hb hp ht hpc h).bindR fun _ ⟨p1, h1⟩ ↦ blk0_go hx hb hp ht p1 h1

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
