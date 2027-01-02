module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Tasks
public import ProverAsm.Bus.X64.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: from its entry to its first task (x86-64)

- `enter_go`: the prologue, to the call of `__tls_get_addr`. `slot_go`: from its return (14) to the worker's slot, empty (1019) or full (33).
- `new_go`: in an empty slot, to the call of `calloc`. `fill_go`: from its return (1041), the block given, to the filled slot (33). `fail_go`: the claim's stop if `calloc` failed.
- `body_go`: from a full slot (33) to the claim's return, with the sums and the rows of all its tasks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpecIn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- **Before the slot is filled**: the slot is as at the entry, and no byte that the claim had is unmapped. -/
structure EntSt [Host] (x : Cx) (m : MachineData) : Prop where
  df : m.df = false
  mem : Mem x none [] m.dmem
  slot : ∀ q, x.In none .slot q → m.dmem.get? q = x.m0.dmem.get? q
  kept : ∀ q, x.rd [] q → (x.m0.dmem.get? q).isSome → (m.dmem.get? q).isSome
  rbx : reg m .rbx = x.E.env
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = x.E.view
  r15 : reg m .r15 = BitVec.ofNat 64 x.c.start

/-- **The worker's slot found**, in R14. -/
structure SlSt [Host] (x : Cx) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  mem : Mem x none [] m.dmem
  slot : ∀ q, x.In none .slot q → m.dmem.get? q = x.m0.dmem.get? q
  kept : ∀ q, x.rd [] q → (x.m0.dmem.get? q).isSome → (m.dmem.get? q).isSome
  rcx : reg m .rcx = x.E.run
  rbp : reg m .rbp = x.E.fold
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = x.sl
  r15 : reg m .r15 = BitVec.ofNat 64 x.c.start

/-- **The slot's block asked for**: at the call of `calloc`, and after it. -/
structure NewSt [Host] (x : Cx) (m : MachineData) : Prop where
  df : m.df = false
  mem : Mem x none [] m.dmem
  slot : ∀ q, x.In none .slot q → m.dmem.get? q = x.m0.dmem.get? q
  rbp : reg m .rbp = x.E.fold
  r12 : reg m .r12 = BitVec.ofNat 64 x.c.start
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = x.sl
  r15 : reg m .r15 = BitVec.ofNat 64 (4800 * x.M.group)

/-- **The slot full** (33), with the buffer `a` and the sums `v`. -/
structure ReadySt [Host] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  body : Body x a [] v x.c.start m.dmem
  rbp : reg m .rbp = x.E.fold
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = x.sl
  r15 : reg m .r15 = BitVec.ofNat 64 x.c.start

/-- **The claim's return**, the slot with the sums `v`. -/
structure RetSt [Host] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (s : MachineState) : Prop where
  pc : s.pc = retOf x.m0
  rsp : rspOf s.data = rspOf x.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → s.data.regs.get64 g = x.m0.regs.get64 g
  df : s.data.df = false
  body : Body x a [] v x.c.stop s.data.dmem

def sN : SState := fr [24, 16, 8, 8, 640] [1, 2, 3, 4] [(.rcx, .ptr 1 0), (.r14, .ptr 5 0)] [] [(.load 1 0 8, 2, 0), (.load 2 8 8, 3, 0), (.label "calloc@GOTPCREL", 4, 0)]
def sM : SState := fr [8, 640] [1] [(.r14, .ptr 2 0)] [] [(.label "memset@GOTPCREL", 1, 0)]

end

sym_walk wE0 := run code jt cuts 0 s0
sym_walk wE14 := run code jt cuts 14 s14
sym_walk wE33 := run code jt cuts 33 s33
sym_walk wE1019 := run code jt cuts 1019 sN
sym_walk wE1041 := run code jt cuts 1041 sM
sym_walk wE1056 := run code jt cuts 1056 frS
sym_walk wE1155 := run code jt cuts 1155 frS

public section

section
variable [Host] {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64}

/-- The bytes of each kind are data memory at the entry. -/
theorem map0 (hx : x.Ok (FoldInv x.E T W x.R)) {κ : Kd} {q : BitVec 64} (h : x.In none κ q) : (x.m0.dmem.get? q).isSome := by
  cases κ with
  | fix =>
    rcases h with (h | h) | ⟨l, hl, -, h⟩
    · exact hx.map q (.inl h)
    · obtain ⟨h1, h2⟩ := (Sym.inRange_iff hx.num.noWrap).1 h.2
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact hx.num.word.1 i hi
    · obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hx.got.1 l hl).2).1 h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact (hx.got.1 l hl).1.1 i hi
  | loc => exact hx.stk0 (hx.loc_stk h)
  | sav => exact hx.stk0 (hx.sav_stk h)
  | slot => exact hx.map q (.inr (.inl (hx.slot_in h)))
  | buf => obtain ⟨a, h, -⟩ := h; cases h
  | tab => exact hx.map q (.inr (.inr (hx.tab_in h)))

/-- **`Mem` with the buffer.** -/
theorem Mem.withBuf {l : List (Nat × BitVec 64)} {d : DataMem} (h : Mem x none l d) {a : BitVec 64} (hm : ∀ q, InRange a (bufBytes x.M) q → (d.get? q).isSome) : Mem x (some a) l d where
  map κ q hq := by
    cases κ with
    | buf => obtain ⟨b, e, hq⟩ := hq; cases e; exact hm q hq
    | fix => exact h.map .fix q hq
    | loc => exact h.map .loc q hq
    | sav => exact h.map .sav q hq
    | slot => exact h.map .slot q hq
    | tab => exact h.map .tab q hq
  low := h.low
  fix := h.fix
  sav := h.sav
  words := h.words

theorem bufNone {bs : List (BitVec 64 × Nat)} : BufO x bs none := fun _ h ↦ by cases h

theorem FOk.off0 (hx : FOk x P W T slots dst) : x.L.rowsOff = 0 := by rw [hx.hL]; rfl

theorem tn_shl7 {E : Env} {y : Sym} : ((Sym.bin .shl .W64 y (.lit 7)).eval E).toNat = (y.eval E).toNat * 128 % 2 ^ 64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((y.eval E) <<< 7).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ}

/-- **The prologue**, to the call of `__tls_get_addr`. -/
theorem enter_go (hx : FOk x P W T slots dst) (hp : Placed code k) :
    Eventually (x.tr []) (fun s ↦ s.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf s.data = Host.addrOf (k + 14) ∧ rspOf s.data = x.B ∧
      reg s.data .rdi = addrOf workerIdTlsIndexLabel ∧ EntSt x s.data) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hx.toOk.nums
  have hF := hx.hF
  have hB : x.B.toNat = (rspOf x.m0).toNat - 1520 := by
    rw [hx.hB, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf x.m0).isLt; omega
  have stk : ∀ i < 1528, scratchRet x.m0 x.S (x.B + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hx.toOk.stk_iff, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have nw : NoWrap x.B 1528 := by unfold NoWrap; omega
  have er : ∀ i < 16, x.In none .fix (x.E.env + BitVec.ofNat 64 i) := fun i hi ↦ .inl (.inl (.inl (LibcWitness.inRange_ofNat hi (by decide))))
  have inB : ∀ q, InRange x.B 1528 q → scratchRet x.m0 x.S q := fun q hq ↦ by
    rw [Sym.inRange_iff nw] at hq; rw [hx.toOk.stk_iff]; omega
  have ap : Apart x.E.env 16 x.B 1528 := apart_of_off (by decide) (by decide) (fun i hi hq ↦ hx.toOk.fix_off (er i hi) (inB _ hq)) nw
  have W1 : Win (x.rd []) (x.wr []) x.m0.dmem [(x.B, 1528), (x.E.env, 16)] [1] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨fun i hi ↦ hx.toOk.stk0 (stk i hi), nw, fun i hi ↦ .inr (.inr (.inl (stk i hi)))⟩
      · exact ⟨fun i hi ↦ map0 hx.toOk (er i hi), hx.inp.noWrap.1, fun i hi ↦ (hx.toOk.rd_wr bufNone (er i hi)).1⟩
    · rcases i with _ | _ | i
      · cases hi
        refine .inr ⟨fun j hj ↦ .inr (.inl (stk j hj)), fun j r' hne h' ↦ ?_⟩
        rcases j with _ | _ | j
        · exact absurd rfl hne
        · cases h'; exact ap.symm
        · cases h'
      · exact .inl (by decide)
      · cases hi
  have hm : Match (wenv x.m0 [(x.B, 1528), (x.E.env, 16)] [1] (Host.addrOf (k + 14)).toBitVec) s0 x.m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf x.m0 = x.B + BitVec.ofInt 64 1520
      rw [hx.hB]; bv_omega
    · exact hx.rdi.trans (ptr0 _).symm
  have W1' : Win (x.rd []) (x.wr []) (⟨x.m0, Host.addrOf (k + 0)⟩ : MachineState).data.dmem [(x.B, 1528), (x.E.env, 16)] [1] := W1
  refine W1'.walk hx.toOk.lift hp wE0 (ret := (Host.addrOf (k + 14)).toBitVec) rfl hm ⟨rfl, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨h3.1, h3.2,
    (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), h1.regs .rdi (.label workerIdTlsIndexLabel) (by decide +kernel), ?_⟩, trivial⟩
  have lim : writesWithin wE0.S0 [(0, 0, 8), (0, 1472, 1520)] = true := by decide +kernel
  have keep : ∀ q, ¬ InRange x.B 1528 q → s.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ Win.byte W1.wf h1 lim fun p hp b n hg i h1 h2 e ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hg <;> exact hq (e ▸ LibcWitness.inRange_ofNat (by dsimp only at h2; omega) (by decide))
  have kp : Kept x.m0.dmem s.data.dmem := h1.kept_ro W1.wf
  have env0 : (Sym.load 1 0 8).eval (wenv x.m0 [(x.B, 1528), (x.E.env, 16)] [1] (Host.addrOf (k + 14)).toBitVec) = x.E.view := by
    have h : WordAt x.m0.dmem (x.E.env + BitVec.ofNat 64 0) 8 x.E.view.toNat := at0 (hx.inp.env.1.of_agree fun i hi ↦ hx.same _ (.inl (.inl (LibcWitness.inRange_ofNat (by omega) (by decide)))))
    exact ldW (env := wenv x.m0 [(x.B, 1528), (x.E.env, 16)] [1] (Host.addrOf (k + 14)).toBitVec) (r := 1) (b := x.E.env) rfl h
  have sv : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 1528 → wrote8 wE0.S0 0 o = true → wroteS wE0.S0 0 o = .reg r → WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 (reg x.m0 r).toNat := fun ho hw hy ↦
    stored h1 (r := 0) (b := x.B) (n := 1528) rfl ho (wrote8_at hw) (by rw [hy]; rfl)
  have hV : ∀ i, x.V + BitVec.ofNat 64 i = x.B + BitVec.ofNat 64 (1472 + i) := fun i ↦ by
    unfold Cx.V; rw [hx.hB, BitVec.ofNat_add]; bv_omega
  have gm : ∀ {r : Reg64} {n : Nat}, (reg x.m0 r).toNat = n → reg x.m0 r = BitVec.ofNat 64 n := fun h ↦ BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, ← h]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm)
  refine ⟨h1.df.trans hx.df, ⟨fun κ q hq ↦ kp q (map0 hx.toOk hq), fun q hq ↦ kp q (hx.toOk.stk0 hq), fun q hq ↦ keep q fun h ↦ hx.toOk.fix_off hq (inB q h), fun i hi ↦ ?_,
    fun _ h ↦ absurd h List.not_mem_nil⟩, fun q hq ↦ keep q fun h ↦ (hx.toOk.slot_off hq).1 (inB q h), fun q _ h ↦ kp q h, (h1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (ptr0 _),
    (h1.regs .r13 (.reg .rdx) (by decide +kernel)).trans (gm hx.rdx), (h1.regs .r14 (.load 1 0 8) (by decide +kernel)).trans env0, (h1.regs .r15 (.reg .rsi) (by decide +kernel)).trans (gm hx.rsi)⟩
  rw [hV]
  interval_cases i
  · exact sv (o := 1472) (r := .rbx) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 1480) (r := .r12) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 1488) (r := .r13) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 1496) (r := .r14) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 1504) (r := .r15) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 1512) (r := .rbp) (by decide) (by decide +kernel) (by decide +kernel)
  · have eR : x.B + BitVec.ofNat 64 (1472 + 8 * 6) = rspOf x.m0 := by rw [hx.hB]; bv_omega
    have mp : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ hx.toOk.stk0 (by rw [hx.toOk.stk_iff, Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (x.savW 6).toNat := by
      have h0 : WordAt x.m0.dmem (rspOf x.m0) 8 (wordOf x.m0.dmem (rspOf x.m0) 8) := ⟨mp, rfl⟩
      have h1 : x.savW 6 = BitVec.ofNat 64 (wordOf x.m0.dmem (rspOf x.m0) 8) := ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h0 (wordOf_lt_pow _ _ 8))
      rwa [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)]
    rw [eR]
    refine hw.of_agree fun i hi ↦ Win.byte W1.wf h1 lim fun p hp b n hg j h1 h2 e ↦ ?_
    have e := congrArg BitVec.toNat e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hg <;> dsimp only at h1 h2 <;> rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e <;> omega

/-- **The worker's slot**, from the return of `__tls_get_addr`. -/
theorem slot_go (hx : FOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 14)) (hrsp : rspOf st.data = x.B + 8#64)
    (hax : reg st.data .rax = x.tb) (h : EntSt x st.data) :
    Eventually (x.tr []) (fun s ↦ SlSt x s.data ∧ (s.pc = Host.addrOf (k + 1019) ∧ wordOf x.m0.dmem x.sl 8 = emptyWord ∨
      s.pc = Host.addrOf (k + 33) ∧ wordOf x.m0.dmem x.sl 8 ≠ emptyWord)) st := by
  have hw := hx.w
  have hlt := hx.lt
  obtain ⟨-, -, -, -, -, -, n2, -⟩ := hx.toOk.task (t := x.c.start) hlt
  have hle := hx.le
  obtain ⟨R1, e1⟩ := hx.toOk.envR none
  obtain ⟨R2, e2⟩ := hx.toOk.viewR none
  obtain ⟨R4, e4⟩ := hx.toOk.runR none
  have R3 := hx.toOk.numR (p := none)
  have R5 := hx.toOk.slotR (p := none)
  obtain ⟨-, a8, -⟩ := e1 _ _ h.mem
  obtain ⟨b0, b8, b16, -⟩ := e2 _ _ h.mem
  obtain ⟨-, c16, -⟩ := e4 _ _ h.mem
  have d0 := at0 (h.mem.num hx.toOk)
  have hT : x.M.T < 2 ^ 64 := (show wordOf st.data.dmem (x.E.view + BitVec.ofNat 64 16) 8 = x.M.T from b16.2) ▸ wordOf_lt_pow _ _ 8
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.env, 16), (x.E.view, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.E.run, 24), (x.sl, 640)]
  have W1 : Win (x.rd []) (x.wr []) st.data.dmem rs [1, 2, 3, 4] :=
    h.mem.win hx.toOk bufNone (rs := [(.loc, x.B, x.F), (.fix, x.E.env, 16), (.fix, x.E.view, 24), (.fix, x.tb + addrOf workerIdDtpoffLabel, 8), (.fix, x.E.run, 24), (.slot, x.sl, 640)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ rfl
  let E := wenv st.data rs [1, 2, 3, 4] 0
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have add : ∀ y z : Sym, (Sym.bin .add .W64 y z).eval E = y.eval E + z.eval E := fun _ _ ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  have v1 : ((Sym.load 2 8 8).eval E).toNat = 1 := loadN (r := 2) rfl b8
  have v2 : ((Sym.load 2 16 8).eval E).toNat = x.M.T := loadN (r := 2) rfl b16
  have v3 : ((Sym.load 3 0 8).eval E).toNat = x.c.worker := loadN (r := 3) rfl d0
  have eS : slotT.eval E = x.sl := by
    unfold slotT ad
    rw [add, pt (r := 2) rfl b0]
    refine congrArg (x.L.slots + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [tn_shl7, tn_add, tn_mul, tn_mul, tn_mul, v3, v1, tn_lit, BitVec.toNat_ofNat]
    show _ = 640 * x.c.worker % _
    omega
  have hm : Match E s14 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp, h.rbx.trans (ptr0 _).symm, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨(add _ _).trans ((congrArg (· + addrOf workerIdDtpoffLabel) hax).trans (ptr0 _).symm), (pt (r := 1) rfl a8).trans (ptr0 _).symm, eS.trans (ptr0 _).symm, trivial⟩
  have v5 : ((Sym.load 5 0 8).eval E).toNat = wordOf x.m0.dmem x.sl 8 := by
    have h1 : WordAt st.data.dmem (x.sl + BitVec.ofNat 64 0) 8 (wordOf x.m0.dmem x.sl 8) := at0 ⟨fun i hi ↦ h.mem.map .slot _ (R5.2.2 i (by show i < 640; omega)),
      wordOf_congr fun i hi ↦ h.slot _ (R5.2.2 i (by show i < 640; omega))⟩
    exact loadN (r := 5) rfl h1
  have e13 : ((Sym.reg .r13).eval E).toNat = x.c.stop := (congrArg _ h.r13).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have e15 : ((Sym.reg .r15).eval E).toNat = x.c.start := (congrArg _ h.r15).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have key : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) → stays S [.r13, .r15] = true → S.reg .rcx = some (.load 1 8 8) →
      S.reg .rbp = some (.load 4 16 8) → S.reg .r14 = some slotT → SlSt x s.data := fun h1 c1 c2 c3 c4 c5 c6 ↦ by
    have q := quiet W1.wf h1 c1
    have s2 := stays_at h1 c3
    exact ⟨(h1.regs .rsp _ c2).trans rfl, h1.df.trans h.df, h.mem.same q, fun p hp ↦ (q p).trans (h.slot p hp), fun p hp hm ↦ by rw [q]; exact h.kept p hp hm,
      (h1.regs .rcx _ c4).trans (pt (r := 1) rfl a8), (h1.regs .rbp _ c5).trans (pt (r := 4) rfl c16), (s2 _ (by simp)).trans h.r13, (h1.regs .r14 _ c6).trans eS, (s2 _ (by simp)).trans h.r15⟩
  refine W1.walk hx.toOk.lift hp wE14 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), .inl ⟨h3, ?_⟩⟩, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨key h1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), .inr ⟨h3, ?_⟩⟩, trivial⟩
  · exfalso
    replace cc : CondsOk E _ := cc
    ev [v1, v2, v3] at cc
    split_ifs at cc
    omega
  · have cc : (SBool.cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)).eval E = true := cc.1
    rw [cv_eq, v5, tn_lit, decide_eq_true_eq] at cc
    exact cc
  · exfalso
    have cc : (SBool.not (.cmp .ult .W64 (.reg .r15) (.reg .r13))).eval E = true := cc.1
    rw [cv_not, Bool.not_eq_true', cv_ult, e13, e15, decide_eq_false_iff_not] at cc
    exact cc hlt
  · have cc : (SBool.cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)).eval E = false := cc.2.1
    rw [cv_eq, v5, tn_lit, decide_eq_false_iff_not] at cc
    exact cc

/-- **From a full slot to the claim's return.** -/
theorem body_go (hx : FOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 33)) (h : ReadySt x a v st.data) :
    Eventually (x.tr bs) (RetSt x a ((List.range' x.c.start (x.c.stop - x.c.start)).foldl (taskSums x.M) v)) st := by
  have hF := hx.hF
  have h0 := hx.off0
  have hlt := hx.lt
  have g2 := hx.inp.group.2
  obtain ⟨R1, e1⟩ := hx.toOk.foldR (some a)
  have R2 := hx.toOk.slotR (p := some a)
  obtain ⟨a0, -⟩ := e1 _ _ h.body.mem
  obtain ⟨-, -, l3, -⟩ := h.body.slot.holds
  have sAt : ∀ o, slotAt x.L x.c.worker (x.L.rowsOff + o) = x.sl + BitVec.ofNat 64 o := fun o ↦ by rw [h0, Nat.zero_add]; rfl
  rw [sAt] at l3
  have l2 : WordAt st.data.dmem (x.sl + BitVec.ofNat 64 8) 8 a.toNat := by
    have e : a = BitVec.ofNat 64 (wordOf st.data.dmem (x.sl + BitVec.ofNat 64 8) 8) := by rw [← sAt, ← h.body.slot.ptr]; rfl
    refine ⟨fun i hi ↦ by rw [add_off]; exact h.body.mem.map .slot _ (R2.2.2 _ (by show _ < 640; omega)), ?_⟩
    conv_rhs => rw [e]
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)).symm
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.fold, 80), (x.sl, 640)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.fold, 80), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] 0
  have hm : Match E s33 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨h.rsp, h.r14.trans (ptr0 _).symm, h.rbp.trans (ptr0 _).symm, trivial⟩ trivial trivial trivial
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have vg : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 (4800 * x.M.group) := ld (b := x.sl) rfl l3
  obtain ⟨n, hn⟩ : ∃ n, x.c.stop - x.c.start = n + 1 := ⟨x.c.stop - x.c.start - 1, by omega⟩
  rw [hn]
  refine W1.walk hx.toOk.lift hp wE33 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  obtain ⟨m1, m2⟩ := h.body.walk hx.toOk hb (Nat.le_of_lt hlt) (l' := []) (rs := [(.fix, x.E.fold, 80), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ W1.wf h1
    (lim := [(0, 24, 32), (0, 128, 136), (0, 152, 168), (0, 184, 200)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
  have sav : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 1472 → wrote8 wE33.S0 0 o = true → wroteS wE33.S0 0 o = y → y.eval E = v →
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦
    stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at hw) (by rw [hy]; exact hv)
  have keep := stays_at h1 (L := [.r13, .r15]) (by decide +kernel)
  have M1 : Mem x (some a) (lLoop x a) s.data.dmem := by
    refine { m1.mem with words := fun w hw ↦ ?_ }
    simp only [lLoop, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sav (o := 24) (y := .load 2 8 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 2) rfl l2)
    · exact sav (o := 128) (y := .ptr 1 0) (by decide) (by decide +kernel) (by decide +kernel) (ptr0 _)
    · exact sav (o := 152) (y := .load 2 16 8) (by decide) (by decide +kernel) (by decide +kernel) vg
    · exact sav (o := 160) (y := .reg .r13) (by decide) (by decide +kernel) (by decide +kernel) h.r13
    · exact sav (o := 184) (y := .ptr 2 24) (by decide) (by decide +kernel) (by decide +kernel) (sAt 24).symm
    · exact sav (o := 192) (y := .load 1 0 8) (by decide) (by decide +kernel) (by decide +kernel) (pt (r := 1) rfl a0)
  have S1 : TaskSt x a v x.c.start s.data := ⟨(h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, ⟨M1, m1.slot, m1.tab⟩,
    (h1.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _), (keep _ (by simp)).trans h.r13, (h1.regs .r14 (.load 2 16 8) (by decide +kernel)).trans vg, (keep _ (by simp)).trans h.r15⟩
  refine (tasks_go hx hadd hb hp n x.c.start v (by omega) (Nat.le_refl _) h3 S1).bindR fun s1 h1 ↦ (ret_go hx hp h1.1 h1.2).monoR fun s2 h2 ↦ ?_
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.body.same hx.toOk (Nat.le_refl _) h2.2.2.2.2⟩

/-- **An empty slot**: to the call of `calloc` for its buffer. -/
theorem new_go (hx : FOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1019)) (h : SlSt x st.data) :
    Eventually (x.tr []) (fun s ↦ s.pc = Kraken.label! "calloc" ∧ retOf s.data = Host.addrOf (k + 1041) ∧ rspOf s.data = x.B ∧ (reg s.data .rdi).toNat = bufBytes x.M ∧
      (reg s.data .rsi).toNat = 1 ∧ NewSt x s.data) st := by
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨R1, e1⟩ := hx.toOk.runR none
  obtain ⟨R2, e2⟩ := hx.toOk.initR none
  obtain ⟨R3, e3⟩ := hx.toOk.groupIR none
  have gm : "calloc" ∈ runtimeSyms := by decide
  have R4 := hx.toOk.gotR (p := none) gm (by decide)
  have R5 := hx.toOk.slotR (p := none)
  obtain ⟨a0, -⟩ := e1 _ _ h.mem
  obtain ⟨-, b8, -⟩ := e2 _ _ h.mem
  obtain ⟨c0, -⟩ := e3 _ _ h.mem
  have g0 := at0 (h.mem.got hx.toOk gm (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (x.E.run, 24), (x.E.initS, 16), (x.E.groupI, 8), (gotAddr "calloc", 8), (x.sl, 640)]
  have W1 : Win (x.rd []) (x.wr []) st.data.dmem rs [1, 2, 3, 4] :=
    h.mem.win hx.toOk bufNone (rs := [(.loc, x.B, x.F), (.fix, x.E.run, 24), (.fix, x.E.initS, 16), (.fix, x.E.groupI, 8), (.fix, gotAddr "calloc", 8), (.slot, x.sl, 640)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ rfl
  let E := wenv st.data rs [1, 2, 3, 4] (Host.addrOf (k + 1041)).toBitVec
  have pt : ∀ {r o n : Nat} {b v : BitVec 64}, rs[r]? = some (b, n) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v.toNat → (Sym.load r o 8).eval E = v := fun {r o n b v} hr h ↦
    ldW (env := E) (r := r) (b := b) (by show ((rs[r]?).map (·.1)).getD 0 = b; rw [hr]; rfl) h
  have vG : (Sym.load 3 0 8).eval E = BitVec.ofNat 64 x.M.group := ld (b := x.E.groupI) rfl c0
  have eG : ((Sym.load 3 0 8).eval E).toNat = x.M.group := loadN (r := 3) rfl c0
  have hm : Match E sN st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rsp, h.rcx.trans (ptr0 _).symm, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨(pt (r := 1) rfl a0).trans (ptr0 _).symm, (pt (r := 2) rfl b8).trans (ptr0 _).symm, (ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp wE1019 (ret := (Host.addrOf (k + 1041)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
    ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
  · exfalso
    have cc := cc.1
    replace cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .mul .W64 (.load 3 0 8) (.lit 38400)) (.bin .mul .W64 (.load 3 0 8) (.lit 38400))) (.lit 0)).eval E = true := cc
    rw [cv_eq, tn_test, tn_mul, eG, tn_lit, tn_lit, decide_eq_true_eq] at cc
    omega
  · have hF := hx.hF
    obtain ⟨m1, m2⟩ := h.mem.walk hx.toOk (bufNone (bs := [])) (l' := []) (rs := [(.fix, x.E.run, 24), (.fix, x.E.initS, 16), (.fix, x.E.groupI, 8), (.fix, gotAddr "calloc", 8), (.slot, x.sl, 640)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ W1.wf h1 (lim := [(0, 0, 8)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)
    have keep := stays_at h1 (L := [.r13, .rbp]) (by decide +kernel)
    have num : ∀ {y : Sym} {n : Nat}, (y.eval E).toNat = n → n < 2 ^ 64 → y.eval E = BitVec.ofNat 64 n := fun h hn ↦ BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
    refine ⟨h3.1.trans (by rw [pt (r := 4) rfl g0]; exact Int64.ofBitVec_toBitVec _), h3.2, (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), ?_, ?_, h1.df.trans h.df, m1,
      fun q hq ↦ (m2 .slot (by rw [hF]; rfl) q hq).trans (h.slot q hq), (keep _ (by simp)).trans h.rbp, (h1.regs .r12 (.reg .r15) (by decide +kernel)).trans h.r15,
      (keep _ (by simp)).trans h.r13, (h1.regs .r14 (.ptr 5 0) (by decide +kernel)).trans (ptr0 _),
      (h1.regs .r15 (.bin .mul .W64 (.load 3 0 8) (.lit 4800)) (by decide +kernel)).trans (num (by rw [tn_mul, eG, tn_lit]; omega) (by omega))⟩
    · rw [show reg s.data .rdi = _ from h1.regs .rdi (.bin .mul .W64 (.load 3 0 8) (.lit 38400)) (by decide +kernel), tn_mul, eG, tn_lit]
      show _ = 38400 * x.M.group
      omega
    · rw [show reg s.data .rsi = _ from h1.regs .rsi (.lit 1) (by decide +kernel)]; rfl
  · exfalso
    have cc := cc.1
    revert cc
    have l : E.load 3 0 8 = BitVec.ofNat 64 x.M.group := vG
    show ¬ SBool.eval E _ = false
    simp only [SBool.eval, Sym.eval, l]
    interval_cases x.M.group <;> decide

/-- **`calloc` failed**: the claim stops at `handle_error`. -/
theorem fail_go (hx : FOk x P W T slots dst) (hp : Placed code k) (hst : ∀ s, ClaimNull (foldCalls k) s → x.stp s) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1041))
    (hrsp : rspOf st.data = x.B + 8#64) (h : NewSt x st.data) (hax : reg st.data .rax = 0) (why : Host.refuses) : Eventually (x.tr []) x.stp st := by
  have gm : "memset" ∈ runtimeSyms := by decide
  have R1 := hx.toOk.gotR (p := none) gm (by decide)
  have R2 := hx.toOk.slotR (p := none)
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (gotAddr "memset", 8), (x.sl, 640)]
  have W1 : Win (x.rd []) (x.wr []) st.data.dmem rs [1] :=
    h.mem.win hx.toOk bufNone (rs := [(.loc, x.B, x.F), (.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] (Host.addrOf (k + 1056)).toBitVec
  have hm : Match E sM st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨hrsp, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨(ptr0 _).symm, trivial⟩
  have run : Eventually (step1Acc (x.rd []) (x.wr []) Host.exe) VecExit st := by
    refine W1.walk (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp wE1041 (ret := (Host.addrOf (k + 1056)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
      ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ ?_, trivial⟩
    · have q := quiet W1.wf h1 (by decide +kernel)
      have W2 : Win (x.rd []) (x.wr []) s.data.dmem [(x.B, x.F)] [] := (h.mem.same q).win hx.toOk bufNone (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
      refine W2.walk (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp wE1155 (ret := (Host.addrOf (k + 1159)).toBitVec) h3 (frM hx ((h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl))
        (by repeat' first | exact trivial | exact rfl | apply And.intro) ⟨fun s' ⟨g1, _, g3⟩ ↦ .done _ ⟨g3.1, ?_⟩, trivial⟩
      rw [show reg s'.data .rdi = _ from g1.regs .rdi (.lit 8) (by decide +kernel)]
      exact ⟨(by decide : BitVec.ofNat 64 8 ≠ 0), why⟩
    · exfalso
      have cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = false := cc.1
      rw [cv_eq, tn_test, show (Sym.reg .rax).eval E = _ from hax, tn_lit, decide_eq_false_iff_not] at cc
      exact cc rfl
  refine ((ClaimNull.of_run (calls := foldCalls k) (s := .c "calloc" (Host.addrOf (k + 1041)) VecExit) (List.mem_singleton_self _) hpc hax why run).of_lift
    fun s P h ↦ hx.toOk.lift s P h).monoR fun s hs ↦ hst s hs

/-- **The new buffer in the slot**, and the sums zero. -/
theorem fill_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1041)) (hrsp : rspOf st.data = x.B + 8#64)
    (h : NewSt x st.data) (hax : reg st.data .rax = a) (ha : a ≠ 0) (hmap : ∀ q, InRange a (bufBytes x.M) q → (st.data.dmem.get? q).isSome) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 33) ∧ ReadySt x a (fun _ _ ↦ 0) s.data) st := by
  have hF := hx.hF
  have h0 := hx.off0
  have hlt := hx.lt
  have hle := hx.le
  obtain ⟨g1, g2⟩ := hx.inp.group
  obtain ⟨-, -, -, -, -, -, n2, -⟩ := hx.toOk.task (t := x.c.start) hlt
  have sAt : ∀ o, slotAt x.L x.c.worker (x.L.rowsOff + o) = x.sl + BitVec.ofNat 64 o := fun o ↦ by rw [h0, Nat.zero_add]; rfl
  have gm : "memset" ∈ runtimeSyms := by decide
  have R1 := hx.toOk.gotR (p := some a) gm (by decide)
  have R2 := hx.toOk.slotR (p := some a)
  have M0 := Mem.withBuf h.mem hmap
  have g0 := at0 (M0.got hx.toOk gm (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B, x.F), (gotAddr "memset", 8), (x.sl, 640)]
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem rs [1] :=
    M0.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ rfl
  let E := wenv st.data rs [1] (Host.addrOf (k + 1056)).toBitVec
  have hm : Match E sM st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨hrsp, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨(ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp wE1041 (ret := (Host.addrOf (k + 1056)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro)
    ⟨fun s ⟨_, cc, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  · exfalso
    have cc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := cc.1
    rw [cv_eq, tn_test, show (Sym.reg .rax).eval E = _ from hax, decide_eq_true_eq] at cc
    exact ha (BitVec.eq_of_toNat_eq cc)
  obtain ⟨m1, m2⟩ := M0.walk hx.toOk hb.opt (l' := []) (rs := [(.fix, gotAddr "memset", 8), (.slot, x.sl, 640)]) ⟨hx.toOk.locR, R1, R2, trivial⟩ W1.wf h1 (lim := [(0, 0, 8), (2, 0, 24)])
    (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)
  have sv : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 640 → wrote8 wE1041.S1 2 o = true → wroteS wE1041.S1 2 o = y → y.eval E = v →
      WordAt s.data.dmem (x.sl + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦ stored h1 (r := 2) (b := x.sl) (n := 640) rfl ho (wrote8_at hw) (by rw [hy]; exact hv)
  have w0 := sv (o := 0) (y := .reg .r15) (by decide) (by decide +kernel) (by decide +kernel) h.r15
  have w8 := sv (o := 8) (y := .reg .rax) (by decide) (by decide +kernel) (by decide +kernel) hax
  have w16 := sv (o := 16) (y := .reg .r15) (by decide) (by decide +kernel) (by decide +kernel) h.r15
  have e48 : (BitVec.ofNat 64 (4800 * x.M.group)).toNat = 4800 * x.M.group := by rw [BitVec.toNat_ofNat]; omega
  rw [e48] at w0 w16
  have keep := stays_at h1 (L := [.r12, .r13, .rbp]) (by decide +kernel)
  have hpc' : s.pc = Kraken.label! "memset" := h3.1.trans (by
    rw [show (Sym.load 1 0 8).eval E = _ from ldW (env := E) (r := 1) (b := gotAddr "memset") rfl g0]; exact Int64.ofBitVec_toBitVec _)
  refine (memset_go hx.toOk hb.opt hpc' ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.df.trans h.df) m1 (fun _ h ↦ absurd h List.not_mem_nil) (κ := .slot) (.inl rfl)
    (R2.sub (o := 24) (m := 576) (by decide) (by decide)) (h1.regs .rdi (.ptr 2 24) (by decide +kernel)) (h1.regs .rsi (.lit 0) (by decide +kernel))
    (by rw [show reg s.data .rdx = _ from h1.regs .rdx (.lit 576) (by decide +kernel)]; rfl)).bindR fun s1 ⟨r, hz⟩ ↦ ?_
  have cs : ∀ g, calleeSaved g = true → reg s1.data g = reg s.data g := r.regs
  have sn : x.sl.toNat + 640 ≤ 2 ^ 64 := R2.2.1
  have hd : ∀ o, o + 8 ≤ 24 → ∀ i < 8, s1.data.dmem.get? (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = s.data.dmem.get? (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_off]
    refine r.rest _ (R2.2.2 _ (by show o + i < 640; omega)) fun hq ↦ ?_
    rw [Sym.inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
    omega
  have w0 := w0.of_agree (hd 0 (by decide))
  have w8 := w8.of_agree (hd 8 (by decide))
  have w16 := w16.of_agree (hd 16 (by decide))
  have z : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := BitVec.add_zero
  have SL : SlotAt x a (fun _ _ ↦ 0) s1.data.dmem := by
    refine ⟨?_, ?_, fun j hj ↦ ?_, ?_, ?_, fun n hn ↦ ?_⟩
    · rw [z] at w0; rw [w0.2]; unfold emptyWord; omega
    · show BitVec.ofNat 64 (wordOf _ (slotAt x.L x.c.worker (x.L.rowsOff + 8)) 8) = a
      rw [sAt, w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · unfold preWords at hj; rw [ite_eq_left h0] at hj; exact absurd hj (Nat.not_lt_zero _)
    · have := sAt 0; rw [Nat.add_zero] at this; rw [this]; exact w0
    · rw [sAt]; exact w16
    · unfold sumsAddr
      rw [sAt]
      refine wordAt_of_digits (show 0 < 256 ^ 8 by decide) fun i hi ↦ ?_
      rw [add_off]
      refine (hz _ (by omega)).trans ?_
      rw [Nat.zero_div]; rfl
  have W2 : Win (x.rd bs) (x.wr bs) s1.data.dmem [(x.B, x.F)] [] := r.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have r12 : reg s1.data .r12 = BitVec.ofNat 64 x.c.start := (cs _ rfl).trans ((keep _ (by simp)).trans h.r12)
  have r13 : reg s1.data .r13 = BitVec.ofNat 64 x.c.stop := (cs _ rfl).trans ((keep _ (by simp)).trans h.r13)
  have e12 : ((Sym.reg .r12).eval (wenv s1.data [(x.B, x.F)] [] 0)).toNat = x.c.start := (congrArg _ r12).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have e13 : ((Sym.reg .r13).eval (wenv s1.data [(x.B, x.F)] [] 0)).toNat = x.c.stop := (congrArg _ r13).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  refine W2.walk hx.toOk.lift hp wE1056 (ret := 0) (r.pc.trans h3.2) (frM hx r.rsp) (by ats) ⟨fun s2 ⟨g1, _, g3⟩ ↦ .done _ ⟨g3, ?_⟩, fun s2 ⟨_, cc, _⟩ ↦ ?_, trivial⟩
  · have q := quiet W2.wf g1 (by decide +kernel)
    have k2 := stays_at g1 (L := [.r13, .r14, .rbp]) (by decide +kernel)
    exact ⟨(g1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, g1.df.trans r.df,
      (show Body x a [] _ x.c.start s1.data.dmem from ⟨r.mem, SL, fun u h1 h2 ↦ absurd h1 (by omega)⟩).same hx.toOk (Nat.le_of_lt hlt) q,
      (k2 _ (by simp)).trans ((cs _ rfl).trans ((keep _ (by simp)).trans h.rbp)), (k2 _ (by simp)).trans r13,
      (k2 _ (by simp)).trans ((cs _ rfl).trans ((h1.regs .r14 (.ptr 2 0) (by decide +kernel)).trans (ptr0 _))), (g1.regs .r15 (.reg .r12) (by decide +kernel)).trans r12⟩
  · exfalso
    ev [e12, e13] at cc
    omega

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
