module

public import ProverAsm.Layout.TableFill.Arith.StepsT
public import ProverAsm.Layout.TableFill.Arith.StepsF
public import ProverAsm.Layout.TableFill.Arith.Site
public import ProverAsm.Layout.TableFill.Deref.Head
public import ProverAsm.Layout.FillJob.ArithFill

/-!
# `Arith::fill`'s contract (`XOR` and `MUL`)

`fillHead`: `AtHead` at `cT x`, by `DEREF`'s `headCols`. `runF`, `runT`: the prologue, the windows' checks, the padding block and `__tls_get_addr`, then
the generic run (`fn_run`) to the return. `arith_spec`: the contract (`FillClauseS`) for both tables; `arith_fill`: with
the trampoline's claims proved.
The fill reads `is_xor` after it probes its stack: the byte at RDI is one that the fill reads (`Entry.selfReads`), so off the stack and the runtime's
(`self_off`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill5 (code)

public section

/-- **`Arith`'s receiver byte is off the stack and the runtime's**: the fill reads it. -/
theorem self_off [Kraken.Labels] {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x) : Off c (reg c.m0 .rdi) :=
  off_reads he (he.selfReads x hk)

theorem fn_like : Deref.DerefLike fn := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

variable [Host] {k : Nat}

/-- **`AtHead` at `cT x`**, from `cT x`'s words and `TP`. -/
theorem fillHead {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x) (hS : (O x).fsz ≤ c.S) {Sr : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 (O x).fsz (Out (O x) c) (fun _ _ => False) (cT x) (Deref.TP c Sr) g st (rtRel c.σ.own)) :
    ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st := by
  obtain ⟨hT, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  exact Deref.headCols he hS (by cases x <;> rfl) (.inr ⟨x, hk⟩) fn_like (B := cT x)
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
    (by cases x <;> rfl) (fun w hw => by
      cases x <;> exact Deref.memW (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
    rfl rfl rfl rfl rfl rfl hA hT hW h61 hta h62 hpad h64

omit [Host] in
/-- The function's numbers. -/
theorem fits {x : Bool} {c : Call} (hk : c.kind = .arith x) {Sd : Nat} (hSd : 8176 + Sd + drainFrame ≤ c.S) :
    Fits fn c Sd :=
  ⟨by decide, hSd, List.mem_cons_self, by rw [hk]; rfl, by decide⟩

/-- **From the entry to `__tls_get_addr`'s return**, `is_xor` `false`, a pool set up or not. -/
theorem atHeadF {c : Call} (he : Entry c) (hk : c.kind = .arith false) (hS : (O false).fsz ≤ c.S) (hp : Placed code k)
    {Sr : Nat}
    (hSr : Sr + 8176 ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr")
    :
    Eventually (step1 Host.exe)
      (fun st => ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO : (O false).fsz = 8176 := rfl
  refine (toHeadF he hk hS hp (self_off he hk)).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJF he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  obtain ⟨_, h2⟩ := h2
  refine (toTF he hk hS hp (by rw [hO]; exact hSr) hmc htls hplt h2).bind fun st3 h3 => ?_
  obtain ⟨_, h3⟩ := h3
  exact .done _ (fillHead he hk hS h3)

/-- **The fill's run**, `is_xor` `false`: a stop or the return with `FillPost`. -/
theorem runF {c : Call} {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    (he : Entry c) (hk : c.kind = .arith false) (hw : c.cold = none) (hS : (O false).fsz ≤ c.S) (hp : Placed code k)
    {Sr Sd : Nat}
    (hSr : Sr + 8176 ≤ c.S) (hSd : 8176 + Sd + drainFrame ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd (.arith false) Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st)
      ⟨c.m0, Host.addrOf k⟩ := by
  exact (atHeadF he hk hS hp hSr hmc htls hplt).bind fun st1 ⟨_, _, A⟩ =>
    fn_run he (fits hk hSd) fn_ok hp rfl hst hso hbud hmem (by rw [hk]; exact hD) hdr hw A

/-- **From the entry to `__tls_get_addr`'s return**, `is_xor` `true`, a pool set up or not. -/
theorem atHeadT {c : Call} (he : Entry c) (hk : c.kind = .arith true) (hS : (O true).fsz ≤ c.S) (hp : Placed code k)
    {Sr : Nat}
    (hSr : Sr + 8176 ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr")
    :
    Eventually (step1 Host.exe)
      (fun st => ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO : (O true).fsz = 8176 := rfl
  refine (toHeadT he hk hS hp (self_off he hk)).bind fun st1 ⟨_, h1⟩ => ?_
  refine (toJT he hk hS hp h1 h1.p).bind fun st2 h2 => ?_
  obtain ⟨_, h2⟩ := h2
  refine (toTT he hk hS hp (by rw [hO]; exact hSr) hmc htls hplt h2).bind fun st3 h3 => ?_
  obtain ⟨_, h3⟩ := h3
  exact .done _ (fillHead he hk hS h3)

/-- **The fill's run**, `is_xor` `true`: a stop or the return with `FillPost`. -/
theorem runT {c : Call} {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    (he : Entry c) (hk : c.kind = .arith true) (hw : c.cold = none) (hS : (O true).fsz ≤ c.S) (hp : Placed code k)
    {Sr Sd : Nat}
    (hSr : Sr + 8176 ≤ c.S) (hSd : 8176 + Sd + drainFrame ≤ c.S) (hmc : MemcpySpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd (.arith true) Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st)
      ⟨c.m0, Host.addrOf k⟩ := by
  exact (atHeadT he hk hS hp hSr hmc htls hplt).bind fun st1 ⟨_, _, A⟩ =>
    fn_run he (fits hk hSd) fn_ok hp rfl hst hso hbud hmem (by rw [hk]; exact hD) hdr hw A

/-- **`Arith::fill`'s contract** (`FillClauseS` for `XOR` and `MUL`): `Sr` bytes of stack for the C library's functions,
`Sd` for a claim. -/
theorem arith_spec_at {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + 8176 ≤ S)
    (hSd : 8176 + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {x : Bool} {Stp : MachineState → Prop}
    (hD : FillClaimAt rt Sd (.arith x) Stp)
    (hdr : DrainSpecMachine rt Sd cell off) : FillClauseAt rt S cell tb off arithVtable.fill (.arith x) Stp := by
  intro σ T pool wp sc a hoff hst hso m he
  have hl : Kraken.label! arithVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  subst hoff
  cases x
  · exact runF (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .arith false, a, m, none⟩) hst hso he rfl rfl
      (show 8176 ≤ S by omega) hp hSr hSd hmc htls hplt hbud hmem hD hdr
  · exact runT (c := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .arith true, a, m, none⟩) hst hso he rfl rfl
      (show 8176 ≤ S by omega) hp hSr hSd hmc htls hplt hbud hmem hD hdr

/-- **`Arith::fill`'s contract** (`FillClauseS` for `XOR` and `MUL`), from the contract at one stop. -/
theorem arith_spec {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k) (hSr : Sr + 8176 ≤ S)
    (hSd : 8176 + Sd + drainFrame ≤ S) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget) {x : Bool} (hD : FillClaimS rt Sd (.arith x))
    (hdr : DrainSpecMachine rt Sd cell off) : FillClauseS rt S cell tb off arithVtable.fill (.arith x) := by
  intro σ T pool wp sc a Stp hoff hst m he
  obtain ⟨Stp', hso, hst', hle⟩ := hst.dispatch
  exact (arith_spec_at hp hSr hSd hmc htls hplt hbud hmem (hD.claimAt Stp') hdr σ T pool wp sc a hoff hst' hso m he).mono
    fun _ h => h.imp_right (hle _)

/-- **`ArithTable::fill`'s contract with its trampoline's claims proved**: the trampoline and its callees placed. -/
theorem arith_fill {kt kc : Nat} {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hpT : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code kt) (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hSr : Sr + 8176 ≤ S) (hSd : 8176 + Sd + drainFrame ≤ S) (hSm : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget)
    (hdr : DrainSpecMachine rt Sd cell off) (x : Bool) : FillClauseS rt S cell tb off arithVtable.fill (.arith x) :=
  arith_spec hp hSr hSd hmc htls hplt (by omega) hmem (fun _ _ _ _ _ _ _ hst => FillTramp.Arith.arith_claim x hst hpT
      hpC le_rfl hSm) hdr

#guard_axioms arith_fill

end

end ProverAsm.Layout.TableFill.Arith
