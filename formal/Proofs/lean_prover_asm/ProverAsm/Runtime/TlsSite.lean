module

public import ProverAsm.Runtime.TlsAccess
public import Elf.X64.Sym.WalkOn

/-!
# Thread-local sites: the site map, its placement, the site's contract

HELD (TLS site-map spike, `docs/ai/prover-fv/drafts/tls-sitemap-spike.md`; not for integration).

- `tlsSitesOf code`: the SITE MAP of a canonical function, computed from its code: each directive `j` that starts
  the two directives of a thread-local access (`tlsPair ld`), with its `…@TLSLD` operand. It is total and exact
  (`mem_tlsSitesOf`): derived from the canonical program, never from the executing host.
- `PlacedTls form code k`: `code` sits in the executing host from directive `k` off its sites (`PlacedOn`), and
  each site `(j, ld)` holds the two directives `form ld` there. The assembly host is `form = tlsPair` (the
  identity; `Placed.tls`). A linked host would hold the linker's relaxed instruction there; Kraken has no
  instruction for it yet (the design note's FS assessment), so no such form is written here.
- `TlsSiteSpec R rt S tls Pre pc pc'`: a site's contract in the step relation `R`, with its own entry condition
  `Pre`: `TlsAccessSpec`'s conclusion. On the assembly host `Pre` is `asmSitePre` (the `tls_index` in place and
  off the access's stack, which the call reads) and the contract is `tlsAccesses_of_call`'s (`tlsSite_asm`). A
  relaxed site reads no `tls_index`, so its `Pre` would not ask for one.
- `siteMapOk`: an explicit site map checked against `tlsSitesOf`; a map that misses a site fails it.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement

@[expose] public section

/-- The label of a RIP-relative `lea` (`leaq l(%rip), r`'s `l`). -/
def leaLabel : Directive → Option Label
  | .instr (.regular _ _ (.lea _ ⟨_, _, .sub (.label l) _⟩)) => some l
  | _ => none

/-- The `…@TLSLD` operand of the thread-local access that starts at directive `j` of `code`, if one does. -/
def tlsSiteAt (code : List Directive) (j : Nat) : Option Label :=
  match code[j]?.bind leaLabel with
  | some ld => if (code.drop j).take 2 = tlsPair ld then some ld else none
  | none => none

/-- **The site map of a function**: each thread-local access of `code` (`tlsPair`), its first directive's index
and its `…@TLSLD` operand, in order. -/
def tlsSitesOf (code : List Directive) : List (Nat × Label) :=
  (List.range code.length).filterMap fun j => (tlsSiteAt code j).map (j, ·)

theorem tlsSiteAt_eq_some {code : List Directive} {j : Nat} {ld : Label} :
    tlsSiteAt code j = some ld ↔ (code.drop j).take 2 = tlsPair ld := by
  constructor
  · intro h
    unfold tlsSiteAt at h
    split at h
    · split at h
      · cases h
        assumption
      · cases h
    · cases h
  · intro h
    have h0 : code[j]? = (tlsPair ld)[0]? := by
      have := congrArg (fun l => l[0]?) h
      simpa using this
    unfold tlsSiteAt
    rw [h0]
    simp only [tlsPair] at h ⊢
    simp [leaLabel, h]

/-- **The site map is total and exact**: `(j, ld)` is in it exactly when directive `j` of `code` starts the
access `tlsPair ld`. -/
theorem mem_tlsSitesOf {code : List Directive} {j : Nat} {ld : Label} :
    (j, ld) ∈ tlsSitesOf code ↔ (code.drop j).take 2 = tlsPair ld := by
  unfold tlsSitesOf
  constructor
  · intro hm
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hm
    cases e : tlsSiteAt code a with
    | none => simp [e] at ha
    | some l =>
      simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact tlsSiteAt_eq_some.mp e
  · intro h
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, by rw [tlsSiteAt_eq_some.mpr h]; rfl⟩
    refine Nat.lt_of_not_le fun hj => ?_
    rw [List.drop_eq_nil_of_le hj] at h
    simp [tlsPair] at h

/-- The indices of `code`'s sites' directives (both of each). -/
def siteIdx (code : List Directive) : List Nat := (tlsSitesOf code).flatMap fun s => [s.1, s.1 + 1]

/-- An explicit site map `M` of `code` is its site map. -/
def siteMapOk (code : List Directive) (M : List (Nat × Label)) : Bool := M == tlsSitesOf code

section
variable [Host]

/-- **`code` placed at `k` with its thread-local sites in the form `form`**: off its sites as `code` (`PlacedOn`),
and at each site `(j, ld)` the two directives `form ld`. -/
def PlacedTls (form : Label → List Directive) (code : List Directive) (k : Nat) : Prop :=
  PlacedOn (siteIdx code) code k ∧ ∀ s ∈ tlsSitesOf code, (Host.prog.drop (k + s.1)).take 2 = form s.2

/-- **The identity placement**: a function placed in the assembly host holds its accesses unrelaxed. -/
theorem _root_.NativeRustcX64.Placed.tls {code : List Directive} {k : Nat} (hp : Placed code k) : ProverAsm.Runtime.PlacedTls ProverAsm.Runtime.tlsPair code k := by
  refine ⟨hp.on _, fun ⟨j, ld⟩ hs => ?_⟩
  have h := ProverAsm.Runtime.mem_tlsSitesOf.mp hs
  have hlen : j + 2 ≤ code.length := by
    have := congrArg List.length h
    simp [ProverAsm.Runtime.tlsPair] at this
    omega
  dsimp only
  rw [← h]
  apply List.ext_getElem?
  intro t
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · have ht : j + t < code.length := by omega
    rw [show k + j + t = k + (j + t) by omega, List.isInfixAt_iff_getElem?.mp hp.1 _ ht,
      List.getElem?_eq_getElem ht]
  · rfl

/-- **A thread-local site's contract** in the step relation `R`, entered where `Pre` holds: from `pc`, with the
runtime's precondition for `S` bytes below the return address a call would push, the machine inevitably reaches
`pc'` with RSP as it was, the direction flag clear, the runtime's postcondition (no gift, the live blocks kept),
the hole kept, and RAX plus each `@DTPOFF` operand the thread-local's address: `TlsAccessSpec`'s conclusion. -/
def TlsSiteSpec (R : MachineState → (MachineState → Prop) → Prop) (rt : Runtime) (S : Nat)
    (tls : Label → BitVec 64) (Pre : MachineData → Prop) (pc pc' : Int64) : Prop :=
  ∀ σ m, RtPre rt (S + 8) σ m → m.df = false → Pre m →
    Eventually R (fun st ↦ st.pc = pc' ∧ rspOf st.data = rspOf m ∧ st.data.df = false ∧
      (∃ σ', RtPost rt (S + 8) σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live) ∧
      HoleKept m st.data ∧ ∀ d, reg st.data .rax + tlsOff d = tls d) ⟨m, pc⟩

/-- The assembly host's entry condition of an access through `ld`: its `tls_index` in place, off the stack. -/
def asmSitePre (S : Nat) (ld : Label) (m : MachineData) : Prop :=
  TlsIndexAt m.dmem (Kraken.label! ld).toBitVec ∧
    ∀ i < 16, ¬ scratchRet m (S + 8) ((Kraken.label! ld).toBitVec + BitVec.ofNat 64 i)

/-- `TlsAccessSpec` is a site's contract on the host's own steps, entered at `asmSitePre`. -/
theorem TlsAccessSpec.site {rt : Runtime} {S : Nat} {tls : Label → BitVec 64} {ld : Label} {pc pc' : Int64}
    (h : TlsAccessSpec rt S tls ld pc pc') :
    TlsSiteSpec (step1 Host.exe) rt S tls (asmSitePre S ld) pc pc' :=
  fun σ m hpre hdf hP => h σ m hpre hdf hP.1 hP.2

/-- **The identity specialization**: on the assembly host, `__tls_get_addr`'s contract and its PLT entry give
each site of a function placed there (`PlacedTls tlsPair`) its contract, from its first directive to the one
after the call, the thread-locals at `tb` plus their `@DTPOFF` operands. -/
theorem tlsSite_asm {rt : Runtime} {S : Nat} {tb : BitVec 64} (htls : TlsGetAddrSpec rt S tb)
    (hplt : PltJmp "__tls_get_addr") {code : List Directive} {k : Nat} (hp : PlacedTls tlsPair code k)
    {j : Nat} {ld : Label} (hs : (j, ld) ∈ tlsSitesOf code) :
    TlsSiteSpec (step1 Host.exe) rt S (fun d ↦ tb + tlsOff d) (asmSitePre S ld)
      (Host.addrOf (k + j)) (Host.addrOf (k + j + 2)) :=
  (tlsAccesses_of_call htls hplt (k + j) ld (hp.2 _ hs)).site

end

end

end ProverAsm.Runtime
