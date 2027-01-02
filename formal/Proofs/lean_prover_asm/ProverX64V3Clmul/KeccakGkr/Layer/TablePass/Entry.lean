module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Tasks
public import ProverAsm.Bus.X64.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: from its entry to the worker's slot (x86-64)

`enter_go`: the prologue, which aligns RSP, to the call of `__tls_get_addr`. `slot_go`: from its return (16) to the worker's slot, empty (657) or full (37).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- The locals' words that the prologue writes: the claim's bounds. -/
def lArg (x : Cx) : List (Nat × BitVec 64) := [(32, BitVec.ofNat 64 x.c.start), (48, BitVec.ofNat 64 x.c.stop)]

/-- **The slot not written yet**: it is as at the entry, and no byte that the claim had is unmapped. -/
structure Fresh [Kraken.Labels] (x : Cx) (l : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  df : m.df = false
  mem : Mem x none l m.dmem
  slot : ∀ q, x.In none .slot q → m.dmem.get? q = x.m0.dmem.get? q
  kept : ∀ q, x.rd [] q → (x.m0.dmem.get? q).isSome → (m.dmem.get? q).isSome
  rbp : reg m .rbp = Cx.fp x

/-- **At the call of `__tls_get_addr`**, and after it. -/
structure EntSt [Kraken.Labels] (x : Cx) (m : MachineData) : Prop extends Fresh x (lArg x) m where
  rbx : reg m .rbx = x.E.env
  r14 : reg m .r14 = x.E.view

/-- **The worker's slot found**, in R14. -/
structure SlSt [Kraken.Labels] (x : Cx) (m : MachineData) : Prop extends Fresh x ((40, x.E.fold) :: lArg x) m where
  rsp : rspOf m = x.B + 8#64
  rcx : reg m .rcx = x.E.run
  rbx : reg m .rbx = x.E.fold
  r14 : reg m .r14 = x.sl

/-- **The slot's block asked for**: at the call of `calloc`, and after it. The scratch is an empty `Vec`. -/
structure NewSt [Kraken.Labels] (x : Cx) (m : MachineData) : Prop extends Fresh x ((72, 8#64) :: (40, x.E.fold) :: lArg x) m where
  rbx : reg m .rbx = BitVec.ofNat 64 (4800 * x.M.group)
  r13 : reg m .r13 = 0
  r14 : reg m .r14 = x.sl

/-- **The slot full** (37), with the buffer `a` and the sums `v`. -/
structure ReadySt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (m : MachineData) : Prop extends At x a ((40, x.E.fold) :: lArg x) v x.c.start m where
  rbx : reg m .rbx = x.E.fold
  r14 : reg m .r14 = x.sl

end

sym_walk wE0 := run code claimJt cuts 0 s0
sym_walk wE8 := run code claimJt cuts 8 s8
sym_walk wE10 := run code claimJt cuts 10 s10
sym_walk wE16 := run code claimJt cuts 16 s16

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {l : List (Nat × BitVec 64)}

theorem TOk.off24 (hx : TOk x P W T slots dst) : x.L.rowsOff = 24 := by rw [hx.hL]; rfl

/-- Fresh memory after a walk that writes only locals. -/
theorem Fresh.walk (hx : TOk x P W T slots dst) {m m' : MachineData} (h : Fresh x l m) {rs : List (Kd × BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hr : AllOf (Rg x none) ((.loc, x.B, x.F) :: rs)) (hwf : (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret).WFRo) {S : SState}
    (hm : Match (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true) {l' : List (Nat × BitVec 64)}
    (hz : limOk ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim l' = true) (hsub : ∀ w ∈ l', w ∈ l) (hlF : ∀ w ∈ l', w.1 + 8 ≤ x.F)
    (hs : spares ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim .slot = true) (hbp : S.reg .rbp = some (.reg .rbp)) : Fresh x l' m' := by
  obtain ⟨m1, m2⟩ := h.mem.walk hx.toOk (bufNone (bs := [])) hr hwf hm hl hz hsub hlF
  exact ⟨hm.df.trans h.df, m1, fun q hq ↦ (m2 .slot hs q hq).trans (h.slot q hq), fun q hq hm' ↦ hm.kept_ro hwf q (h.kept q hq hm'), (hm.regs .rbp _ hbp).trans h.rbp⟩

/-- Fresh memory after a call of the allocator or `__tls_get_addr`. -/
theorem Fresh.back (hx : TOk x P W T slots dst) {st st' : MachineState} (h : Fresh x l st.data) (hrsp : rspOf st.data = x.B) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F)
    (hc : CallBack x.S x.S' x.RN x.WN x.m0 [] (fun _ ↦ False) st st') : Fresh x l st'.data := by
  obtain ⟨M1, kin⟩ := h.mem.back hx.toOk bufNone hrsp hc hl
  exact ⟨hc.df, M1, fun q hq ↦ (kin .slot q hq).trans (h.slot q hq), fun q hq hm ↦ hc.mapped q hq (h.kept q hq hm), (hc.regs .rbp rfl).trans h.rbp⟩

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ}

/-- **The pushes**: the saved registers are in the frame. -/
theorem push_go (hx : TOk x P W T slots dst) (hp : Placed code k) :
    Eventually (x.tr []) (fun s ↦ s.pc = Host.addrOf (k + 8) ∧ rspOf s.data = x.V ∧ Fresh x [] s.data ∧ reg s.data .rdi = x.E.env ∧ reg s.data .rsi = BitVec.ofNat 64 x.c.start ∧
      reg s.data .rdx = BitVec.ofNat 64 x.c.stop) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hx.toOk.nums
  have hs : ∀ i < 56, InRange x.V 56 (x.V + BitVec.ofNat 64 i) := fun i hi ↦ LibcWitness.inRange_ofNat hi (by decide)
  have stk : ∀ i < 56, scratchRet x.m0 x.S (x.V + BitVec.ofNat 64 i) := fun i hi ↦ hx.toOk.sav_stk (hs i hi)
  have W1 : Win (x.rd []) (x.wr []) (⟨x.m0, Host.addrOf (k + 0)⟩ : MachineState).data.dmem [(x.V, 56)] [] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ .inr ?_⟩
    · obtain rfl := List.mem_singleton.1 hr
      exact ⟨fun i hi ↦ hx.toOk.stk0 (stk i hi), hx.toOk.sav_nw, fun i hi ↦ .inr (.inr (.inl (stk i hi)))⟩
    · rcases i with _ | i
      · cases hi
        refine ⟨fun j hj ↦ .inr (.inl (stk j hj)), fun j r' hne h' ↦ ?_⟩
        rcases j with _ | j
        · exact absurd rfl hne
        · cases h'
      · cases hi
  have eV : x.V + 48#64 = rspOf x.m0 := by unfold Cx.V; bv_omega
  have hm : Match (wenv x.m0 [(x.V, 56)] [] 0) s0 x.m0 := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨eV.symm, trivial⟩ trivial trivial trivial
  refine W1.walk hx.toOk.lift hp wE0 (ret := 0) rfl hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨h3, (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), ?_, ?_, ?_, ?_⟩, trivial⟩
  rotate_left
  · exact (h1.regs .rdi (.reg .rdi) (by decide +kernel)).trans hx.rdi
  · exact (h1.regs .rsi (.reg .rsi) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, ← hx.rsi]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm))
  · exact (h1.regs .rdx (.reg .rdx) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, ← hx.rdx]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm))
  have lim : writesWithin wE0.S0 [(0, 0, 48)] = true := by decide +kernel
  have keep : ∀ q, ¬ InRange x.V 48 q → s.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ Win.byte W1.wf h1 lim fun p hp b n hg i h1 h2 e ↦ by
    obtain rfl := List.mem_singleton.1 hp
    cases hg
    exact hq (e ▸ LibcWitness.inRange_ofNat h2 (by decide))
  have inV : ∀ q, InRange x.V 48 q → InRange x.V 56 q := fun q h ↦ Nat.lt_of_lt_of_le h (by decide)
  have kp : Kept x.m0.dmem s.data.dmem := h1.kept_ro W1.wf
  have sv : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 56 → wrote8 wE0.S0 0 o = true → wroteS wE0.S0 0 o = .reg r → WordAt s.data.dmem (x.V + BitVec.ofNat 64 o) 8 (reg x.m0 r).toNat := fun ho hw hy ↦
    stored h1 (r := 0) (b := x.V) (n := 56) rfl ho (wrote8_at hw) (by rw [hy]; rfl)
  refine ⟨h1.df.trans hx.df, ⟨fun κ q hq ↦ kp q (map0 hx.toOk hq), fun q hq ↦ kp q (hx.toOk.stk0 hq), fun q hq ↦ keep q fun h ↦ hx.toOk.fix_off hq (hx.toOk.sav_stk (inV q h)), fun i hi ↦ ?_,
    fun _ h ↦ absurd h List.not_mem_nil⟩, fun q hq ↦ keep q fun h ↦ (hx.toOk.slot_off hq).1 (hx.toOk.sav_stk (inV q h)), fun q _ h ↦ kp q h, h1.regs .rbp (.ptr 0 40) (by decide +kernel)⟩
  interval_cases i
  · exact sv (o := 0) (r := .rbx) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 8) (r := .r12) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 16) (r := .r13) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 24) (r := .r14) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 32) (r := .r15) (by decide) (by decide +kernel) (by decide +kernel)
  · exact sv (o := 40) (r := .rbp) (by decide) (by decide +kernel) (by decide +kernel)
  · have eR : x.V + BitVec.ofNat 64 (8 * 6) = rspOf x.m0 := eV
    have mp : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ hx.toOk.stk0 (by rw [hx.toOk.stk_iff, Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (x.savW 6).toNat := by
      have h0 : WordAt x.m0.dmem (rspOf x.m0) 8 (wordOf x.m0.dmem (rspOf x.m0) 8) := ⟨mp, rfl⟩
      have h1 : x.savW 6 = BitVec.ofNat 64 (wordOf x.m0.dmem (rspOf x.m0) 8) := ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h0 (wordOf_lt_pow _ _ 8))
      rwa [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)]
    rw [eR]
    refine hw.of_agree fun i hi ↦ keep _ fun hq ↦ ?_
    rw [Sym.inRange_iff (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hq
    omega

/-- **The prologue**, to the call of `__tls_get_addr`. -/
theorem enter_go (hx : TOk x P W T slots dst) (hp : Placed code k) :
    Eventually (x.tr []) (fun s ↦ s.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf s.data = Host.addrOf (k + 16) ∧ rspOf s.data = x.B ∧
      reg s.data .rdi = addrOf workerIdTlsIndexLabel ∧ EntSt x s.data) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  refine (push_go hx hp).bindR fun s1 ⟨p1, r1, F1, d1, i1, j1⟩ ↦ ?_
  have W1 : Win (x.rd []) (x.wr []) s1.data.dmem [] [] := winNil
  have hm : Match (wenv s1.data [] [] 0) s8 s1.data := match_ofMachine_ro trivial trivial trivial trivial trivial
  refine W1.walk hx.toOk.lift hp wE8 (ret := 0) p1 hm (by ats) ⟨fun s2 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have q := quiet W1.wf h1 (by decide +kernel)
  have kp := stays_at h1 (L := [.rbp, .rdi, .rsi, .rdx]) (by decide +kernel)
  have r2 : rspOf s2.data = x.B + 8#64 := by
    refine (h1.regs .rsp (.bin .sub .W64 (.bin .and .W64 (.reg .rsp) (.lit 18446744073709551584)) (.lit 1408)) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (rspOf s1.data &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1408 = _
    rw [r1, hx.hB]
    generalize x.V &&& BitVec.ofNat 64 18446744073709551584 = y
    bv_omega
  have M2 : Mem x none [] s2.data.dmem := F1.mem.same q
  obtain ⟨R1, e1⟩ := hx.toOk.envR none
  obtain ⟨a0, -⟩ := e1 _ _ M2
  have W2 : Win (x.rd []) (x.wr []) s2.data.dmem [(x.B, x.F), (x.E.env, 16)] [1] := M2.win hx.toOk bufNone (rs := [(.loc, x.B, x.F), (.fix, x.E.env, 16)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  have hm2 : Match (wenv s2.data [(x.B, x.F), (x.E.env, 16)] [1] (Host.addrOf (k + 16)).toBitVec) s10 s2.data :=
    match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨r2, (kp _ (by simp)).trans (d1.trans (ptr0 _).symm), trivial⟩ trivial trivial trivial
  refine W2.walk hx.toOk.lift hp wE10 (ret := (Host.addrOf (k + 16)).toBitVec) h3 hm2 ⟨rfl, trivial⟩ ⟨fun s ⟨g1, _, g3⟩ ↦ .done _ ⟨g3.1, g3.2,
    (g1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), g1.regs .rdi (.label workerIdTlsIndexLabel) (by decide +kernel), ?_⟩, trivial⟩
  have hF := hx.hF
  have F2 : Fresh x [] s2.data := ⟨h1.df.trans F1.df, M2, fun p hp ↦ (q p).trans (F1.slot p hp), fun p hp hm ↦ by rw [q]; exact F1.kept p hp hm, (kp _ (by simp)).trans F1.rbp⟩
  have F3 : Fresh x [] s.data := F2.walk hx (rs := [(.fix, x.E.env, 16)]) ⟨hx.toOk.locR, R1, trivial⟩ W2.wf g1 (lim := [(0, 0, 8), (0, 32, 40), (0, 48, 56)]) (by decide +kernel)
    (by rw [hF]; rfl) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil) (by rw [hF]; rfl) (by decide +kernel)
  have sav : ∀ {o : Nat} {y : Sym} {v : BitVec 64}, o + 8 ≤ 1416 → wrote8 wE10.S0 0 o = true → wroteS wE10.S0 0 o = y → y.eval (wenv s2.data [(x.B, x.F), (x.E.env, 16)] [1] (Host.addrOf (k + 16)).toBitVec) = v →
      WordAt s.data.dmem (x.B + BitVec.ofNat 64 o) 8 v.toNat := fun ho hw hy hv ↦
    stored g1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at hw) (by rw [hy]; exact hv)
  have w1 := sav (o := 32) (y := .reg .rsi) (by decide) (by decide +kernel) (by decide +kernel) ((kp _ (by simp)).trans i1)
  have w2 := sav (o := 48) (y := .reg .rdx) (by decide) (by decide +kernel) (by decide +kernel) ((kp _ (by simp)).trans j1)
  exact ⟨{ F3 with mem := (F3.mem.cons w2).cons w1 }, (g1.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (ptr0 _), (g1.regs .r14 (.load 1 0 8) (by decide +kernel)).trans (ldW (b := x.E.env) rfl a0)⟩

/-- **The worker's slot**, from the return of `__tls_get_addr`. -/
theorem slot_go (hx : TOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16)) (hrsp : rspOf st.data = x.B + 8#64)
    (hax : reg st.data .rax = x.tb) (h : EntSt x st.data) :
    Eventually (x.tr []) (fun s ↦ SlSt x s.data ∧ (s.pc = Host.addrOf (k + 657) ∧ wordOf x.m0.dmem x.sl 8 = emptyWord ∨
      s.pc = Host.addrOf (k + 37) ∧ wordOf x.m0.dmem x.sl 8 ≠ emptyWord)) st := by
  have hw := hx.w
  have hF := hx.hF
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
    unfold slotT add2
    rw [add, pt (r := 2) rfl b0]
    refine congrArg (x.L.slots + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [tn_shl7, tn_add, tn_mul, tn_mul, tn_mul, v3, v1, tn_lit, BitVec.toNat_ofNat]
    show _ = 640 * x.c.worker % _
    omega
  have hm : Match E s16 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp, h.rbx.trans (ptr0 _).symm, h.r14.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨(add _ _).trans ((congrArg (· + addrOf workerIdDtpoffLabel) hax).trans (ptr0 _).symm), (pt (r := 1) rfl a8).trans (ptr0 _).symm, eS.trans (ptr0 _).symm, trivial⟩
  have v5 : ((Sym.load 5 0 8).eval E).toNat = wordOf x.m0.dmem x.sl 8 := by
    have h1 : WordAt st.data.dmem (x.sl + BitVec.ofNat 64 0) 8 (wordOf x.m0.dmem x.sl 8) := at0 ⟨fun i hi ↦ h.mem.map .slot _ (R5.2.2 i (by show i < 640; omega)),
      wordOf_congr fun i hi ↦ h.slot _ (R5.2.2 i (by show i < 640; omega))⟩
    exact loadN (r := 5) rfl h1
  have e48 : ((Sym.load 0 48 8).eval E).toNat = x.c.stop := h.mem.loadN (by simp [lArg]) (by omega)
  have e32 : ((Sym.load 0 32 8).eval E).toNat = x.c.start := h.mem.loadN (by simp [lArg]) (by omega)
  have key : ∀ {S : SState} {s : MachineState}, Match E S s.data → writesWithin S [(0, 40, 48)] = true → S.reg .rsp = some (.ptr 0 8) → S.reg .rbp = some (.reg .rbp) →
      wrote8 S 0 40 = true → wroteS S 0 40 = .load 4 16 8 → S.reg .rcx = some (.load 1 8 8) → S.reg .rbx = some (.load 4 16 8) → S.reg .r14 = some slotT →
      SlSt x s.data := fun {S s} h1 c1 c2 c3 w1 w2 c4 c5 c6 ↦ by
    have F : Fresh x (lArg x) s.data := h.walk hx (rs := [(.fix, x.E.env, 16), (.fix, x.E.view, 24), (.fix, x.tb + addrOf workerIdDtpoffLabel, 8), (.fix, x.E.run, 24), (.slot, x.sl, 640)])
      ⟨hx.toOk.locR, R1, R2, R3, R4, R5, trivial⟩ W1.wf h1 (lim := [(0, 40, 48)]) c1 (by rw [hF]; rfl) (fun _ h ↦ h) (by rw [hF]; simp [lArg]) (by rw [hF]; rfl) c3
    have w : WordAt s.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.E.fold.toNat :=
      stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at w1) (by rw [w2]; exact pt (r := 4) rfl c16)
    exact ⟨{ F with mem := F.mem.cons w }, (h1.regs .rsp _ c2).trans rfl, (h1.regs .rcx _ c4).trans (pt (r := 1) rfl a8), (h1.regs .rbx _ c5).trans (pt (r := 4) rfl c16), (h1.regs .r14 _ c6).trans eS⟩
  refine W1.walk hx.toOk.lift hp wE16 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _ ⟨key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), .inl ⟨h3, ?_⟩⟩, fun s ⟨h1, cc, h3⟩ ↦ ?_, fun s ⟨h1, cc, h3⟩ ↦ .done _
    ⟨key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), .inr ⟨h3, ?_⟩⟩, trivial⟩
  · exfalso
    replace cc : CondsOk E _ := cc
    ev [v1, v2, v3] at cc
    split_ifs at cc
    omega
  · have cc : (SBool.cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)).eval E = true := cc.1
    rw [cv_eq, v5, tn_lit, decide_eq_true_eq] at cc
    exact cc
  · exfalso
    have cc : (SBool.not (.cmp .ult .W64 (.load 0 32 8) (.load 0 48 8))).eval E = true := cc.1
    rw [cv_not, Bool.not_eq_true', cv_ult, e32, e48, decide_eq_false_iff_not] at cc
    exact cc hlt
  · have cc : (SBool.cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)).eval E = false := cc.2.1
    rw [cv_eq, v5, tn_lit, decide_eq_false_iff_not] at cc
    exact cc

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
