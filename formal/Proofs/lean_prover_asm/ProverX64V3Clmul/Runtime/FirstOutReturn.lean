module

public import ProverX64V3Clmul.Runtime.FirstOutLibrary
public import ProverX64V3Clmul.Runtime.HostSame
public import ProverX64V3Clmul.Runtime.CutHost
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import ProverAsm.Runtime.X64.MaskedCall
public meta import ProverX64V3Clmul.Runtime.BodyOff
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The first return of a call, outside the pool's dispatches (x86-64)

A theorem on a call says that each run comes to the return address with the result, or to a stop. **`FirstBack`** says it of one execution, and that each place before at the return address is inside a dispatch of the pool (`InDispatch`).

**`firstBack`** and, for a cut inside a function, **`firstAtWorld`** give it from the theorem for each host, if the return address is in none of the functions that the call runs (`BackOff`). `BackWorld`: what such a theorem gets at a host: the code, the C library's contracts, and `drain`'s.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause
open ProverAsm.Runtime.X64.PoolInit (LibraryAt)

@[expose] public section

/-- **The address `a` is that of no instruction of the functions `bodies`, and no entry of the C library.** -/
structure BackOff [Host] (bodies : List (List Directive)) (a : Int64) : Prop where
  code : ∀ F ∈ bodies, ∀ k, Placed F k → ¬ InBody k F.length a
  library : ¬ Host.library.entry a

/-- **From the place `i` the execution `r` comes to a place with `G`, and each place before at the address `a` is inside a dispatch of the pool** that `r` made from `i` on. -/
def FirstBack [Host] (rt : Runtime) (S Sw : Nat) (cell : BitVec 64) (off : Nat) (r : Nat → MachineState) (i : Nat) (a : Int64) (G : MachineState → Prop) : Prop :=
  ∃ j, i ≤ j ∧ G (r j) ∧ ∀ l, i ≤ l → l < j → (r l).pc = a → InDispatch rt S Sw cell off r i l

/-- **The linkage table's entry of `__tls_get_addr` passes neither `a` nor `drain`'s entry**: its contract holds also at the host with data there. It is code of the linked file. -/
def StubOff [H : Host] (a : Int64) : Prop := @PltJmp (H.mask (AtBad fun q ↦ q = a ∨ q = Kraken.label! drainLabel)) "__tls_get_addr"

/-- **What a theorem on a call gets at the host `H'`**: the same labels and addresses as at `H`, the functions `bodies`, the C library's contracts with its `rt.budget` bytes of stack, and the one of `drain` for a worker's stack from `S` to `Sw`. -/
structure BackWorld (H H' : Host) (bodies : List (List Directive)) (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  same : HostSame H' H
  code : ∀ F ∈ bodies, ∃ k, @Placed H' F k
  library : @LibraryAt H' rt rt.budget tb
  bcmp : @BcmpSpecDf H' rt.budget
  drain : ∀ S', S ≤ S' → S' ≤ Sw → @DrainSpec H' rt S' cell off

end

public section

theorem standHost_same {H : Host} {B : Int64 → Prop} {D : Int64} {r : Nat → MachineState} {p l : Nat} : HostSame (standHost H B D r p l) H := ⟨standHost_labels, funext standHost_addrOf, rfl, rfl⟩

private theorem drain_one : ∃ i, ProverX64V3Clmul.Pool.ParallelDrain.code[1]? = some (.instr i) := by
  have h : (match ProverX64V3Clmul.Pool.ParallelDrain.code[1]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

private theorem drain_site : siteOk ProverX64V3Clmul.Pool.ParallelDrain.code 0 = true := by heavy_decide

private theorem drain_zero : ProverX64V3Clmul.Pool.ParallelDrain.code[0]? = some (.label drainLabel) := by
  have h : (match ProverX64V3Clmul.Pool.ParallelDrain.code[0]? with | some (Kraken.Directive.label l) => l == drainLabel | _ => false) = true := by heavy_decide
  split at h
  · next l hl => rw [hl, eq_of_beq h]
  · cases h

private theorem wake_up [Host] {S S' : Nat} (hle : S ≤ S') (h : Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m) fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false) :
    Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false := fun m ⟨⟨a, hm⟩, hc⟩ hb t ht ↦
  have ⟨h1, h2, ⟨so, sv⟩, hd⟩ := h m ⟨⟨StackOk.down a hle, hm⟩, hc⟩ hb t ht
  ⟨h1, h2, ⟨ProverAsm.Runtime.SameOutside.mono so fun _ ↦ scratch_mono' a hle, sv⟩, hd⟩

/-- **Code without an instruction at `a` is placed at the host that stands still.** -/
theorem standHost_body [H : Host] {F : List Directive} {k kd : Nat} {a : Int64} {r : Nat → MachineState} {p l : Nat} (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (ha : ¬ InBody k F.length a)
    (hd : apart F ProverX64V3Clmul.Pool.ParallelDrain.code = true) (h : Placed F k) : @Placed (standHost H (· = a) (Kraken.label! drainLabel) r p l) F k :=
  standHost_placed (h.mask fun q hq hz he ↦ by
    rcases he with he | he
    · exact ha ⟨q, hq, hz, Eq.symm he⟩
    · exact off_site (offOk_mk hd drain_site (Nat.le_refl _)) h hkd ⟨q, hq, hz, (Eq.symm (hkd.label drain_zero)).trans (Eq.symm he)⟩)

/-- **The first arrival at the address `a`, from a theorem for each host.** `T`: the theorem, for each host with what it gets there. `run`: the functions that it runs, but for `drain`, which is code too. `E`: what it takes more, which holds at the host itself (`e0`) and at each host that stands still (`e1`). -/
theorem firstAtWorld [H : Host] {E : Host → Prop} {run : List (List Directive)} {rt : Runtime} {S Sw off i : Nat} {tb cell : BitVec 64} {r : Nat → MachineState} {a : Int64} {G : MachineState → Prop} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp)
    (code : ∀ F ∈ ProverX64V3Clmul.Pool.ParallelDrain.code :: run, ∃ k, Placed F k) (hap : (run.all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true) (C : RuntimeContracts rt S Sw tb cell off)
    (L : LibraryAnswers rt rt.budget tb) (ho : BackOff (ProverX64V3Clmul.Pool.ParallelDrain.code :: run) a) (hs : StubOff a) (e0 : E H) (e1 : ∀ l, E (standHost H (· = a) (Kraken.label! drainLabel) r i l))
    (T : ∀ H', BackWorld H H' run rt S Sw tb cell off → E H' → Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) G (r i)) :
    FirstBack rt S Sw cell off r i a G := by
  obtain ⟨kd, hkd⟩ := code _ (List.mem_cons_self ..)
  have hS : rt.budget ≤ S := C.1.1.1
  have hplt : PltJmp "__tls_get_addr" := C.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdl : Kraken.label! drainLabel = Host.addrOf (kd + 0) := hkd.label drain_zero
  have hD : ¬ Host.library.entry (Kraken.label! drainLabel) := by
    obtain ⟨_, h1⟩ := drain_one
    rw [hdl]
    exact label_noLib hkd drain_zero h1
  have hB : ∀ q, q = a → ¬ Host.library.entry q := fun q hq ↦ hq ▸ ho.library
  have hBD : ¬ Kraken.label! drainLabel = a := fun h ↦ by
    obtain ⟨j, hj, -, hp, hz, e⟩ := site_in drain_site hkd
    refine ho.code _ (List.mem_cons_self ..) kd hkd ⟨j, hp, hz, ?_⟩
    rw [← h, hdl]
    exact e
  refine first_outside (B := (· = a)) (D := Kraken.label! drainLabel) hr hb (T H ⟨⟨rfl, rfl, rfl, rfl⟩, fun F hF ↦ code F (List.mem_cons_of_mem _ hF), (L.contracts hplt).1, (L.contracts hplt).2, C.2.1⟩ e0) fun l _ _ hn ↦ T _ ?_ (e1 l)
  have L' : @LibraryAnswers (standHost H (· = a) (Kraken.label! drainLabel) r i l) rt rt.budget tb := standHost_answers hB hD L
  have hp' : @PltJmp (standHost H (· = a) (Kraken.label! drainLabel) r i l) "__tls_get_addr" := standHost_stub hB hD hs
  obtain ⟨h1, h2⟩ := @LibraryAnswers.contracts (standHost H (· = a) (Kraken.label! drainLabel) r i l) _ _ _ L' hp'
  refine ⟨standHost_same, fun F hF ↦ ?_, h1, h2, fun S' h1 h2 ↦ ?_⟩
  · obtain ⟨k, hk⟩ := code F (List.mem_cons_of_mem _ hF)
    exact ⟨k, standHost_body hkd (ho.code F (List.mem_cons_of_mem _ hF) k hk) (List.all_eq_true.1 hap F hF) hk⟩
  · exact standHost_drain h1 h2 (C.2.1 S' h1 h2) hB hD hBD (L.entries _ (by simp)) (fun _ h ↦ wake_up h L.wake) hn

/-- **The first return of a call, from a theorem for each host.** `a`: the return address. -/
theorem firstBack [H : Host] {run : List (List Directive)} {rt : Runtime} {S Sw off i : Nat} {tb cell : BitVec 64} {r : Nat → MachineState} {a : Int64} {G : MachineState → Prop} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp)
    (code : ∀ F ∈ ProverX64V3Clmul.Pool.ParallelDrain.code :: run, ∃ k, Placed F k) (hap : (run.all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true) (C : RuntimeContracts rt S Sw tb cell off)
    (L : LibraryAnswers rt rt.budget tb) (ho : BackOff (ProverX64V3Clmul.Pool.ParallelDrain.code :: run) a) (hs : StubOff a) (T : ∀ H', BackWorld H H' run rt S Sw tb cell off → Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) G (r i)) :
    FirstBack rt S Sw cell off r i a G :=
  firstAtWorld (E := fun _ ↦ True) hr hb code hap C L ho hs trivial (fun _ ↦ trivial) fun H' W _ ↦ T H' W

/-- **A cut in the function `F`**, at its directive `n`, whose instruction is the directive `c` at the same address: `F` but for `c` is placed at the host that stands still. -/
theorem standHost_but [H : Host] {F : List Directive} {k kd n c : Nat} {i : Instr} {r : Nat → MachineState} {p l : Nat} (hkd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (h : Placed F k) (hi : F[c]? = some (.instr i)) (ha : Host.addrOf (k + c) = Host.addrOf (k + n))
    (hd : apart F ProverX64V3Clmul.Pool.ParallelDrain.code = true) : @Sym.PlacedBut (standHost H (· = Host.addrOf (k + n)) (Kraken.label! drainLabel) r p l) c F k := by
  have hlen : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have hz : 0 < Host.layout.size (k + c) := Sym.instr_size_pos (((List.isInfixAt_iff_getElem?.1 h.1 c hlen).trans (List.getElem?_eq_getElem hlen).symm).trans hi)
  refine placedBut_masked (M := AtBad fun q ↦ q = Host.addrOf (k + n) ∨ q = Kraken.label! drainLabel) h hi (.inl ha) fun j hj hne hz' he ↦ ?_
  rcases he with he | he
  · exact hne (Nat.add_left_cancel (addr_unique hz' hz (Eq.trans he ha.symm)))
  · exact off_site (offOk_mk hd drain_site (Nat.le_refl _)) h hkd ⟨j, hj, hz', (Eq.symm (hkd.label drain_zero)).trans (Eq.symm he)⟩

/-- **The address of a cut is in none of the other functions**, and no entry of the library. -/
theorem backOff_cut [H : Host] {bodies : List (List Directive)} {F : List Directive} {k n c : Nat} {i : Instr} (h : Placed F k) (hi : F[c]? = some (.instr i)) (ha : Host.addrOf (k + c) = Host.addrOf (k + n)) (hs : siteOk F n = true) (hap : (bodies.all fun G ↦ apart G F) = true) :
    BackOff bodies (Host.addrOf (k + n)) :=
  ⟨fun G hG _ hj ↦ off_site (offOk_mk (List.all_eq_true.1 hap G hG) hs (Nat.le_refl _)) hj h, by rw [← ha]; exact instr_noLib h hi⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.firstAtWorld
#guard_axioms ProverX64V3Clmul.DispKit.standHost_but
#guard_axioms ProverX64V3Clmul.DispKit.backOff_cut
