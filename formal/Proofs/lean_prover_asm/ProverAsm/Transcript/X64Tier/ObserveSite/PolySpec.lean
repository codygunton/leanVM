module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PolyCuts
public import ProverAsm.Transcript.X64Tier.ObserveSite.PsSteps
public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirGrind
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.ReserveStop.Handoff

/-!
# The last polynomial and its `grind` in `whir::recursive_prover_with_prepared_basis` meet their contract

- `add_step`: from the loop's head (7687) with a scalar left, the call of `add_scalar` (7691) meets its contract's
  precondition and returns (7692) in the state `Added`, or stops in the allocator;
- `next_step`: from there to the head with one scalar less, or to the loop's exit (7695) after the last one;
- `last_step`: from the exit the call of `grind` (7697) meets `GrindPre` and returns (7698).

**`poly_spec`**: the whole piece meets `PolyPre` to `PolyPost`, given the contracts of `add_scalar` and `grind`, by
induction on the scalars.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Contract.GrindSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Statement.Commit.X64 (frameAt Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

public section

theorem scalarsBytes_length (xs : List E) : (scalarsBytes xs).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (x.toBytes ++ scalarsBytes xs).length = _
    have h24 : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
    rw [List.length_append, ih, h24, List.length_cons]
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {tb cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)}
  {h : PsHeap} {x : E} {xs : List E} {ps : BitVec 64} {m : MachineData}

/-- The round constants are none of the runtime's: they are among `first_nonce`'s tables. -/
theorem rc_own (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) :
    NotOwned σ [(Statement.TranscriptTier.rcAddr, rcSize)] := by
  obtain ⟨⟨mc, -, -, -, hpre⟩, -⟩ := hg
  rintro q ⟨r, hr, hin⟩
  obtain rfl := List.mem_singleton.mp hr
  exact hpre.1.2.2.2.2.2.1 q ⟨_, List.mem_cons_of_mem _ Grind.rc_tables, hin⟩

/-- **The state after a call of `add_scalar`** (7692) that started at the loop's head in `m` with the scalars `x :: xs`:
the scalar observed and appended, everything else that the loop and `grind` need as at the head. -/
@[expose] def Added (rt : Runtime) (S S' : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (x : E) (xs : List E)
    (ps : BitVec 64) (m : MachineData) (σ' : RtState) (pv : VecHdr) (d : MachineData) : Prop :=
  SiteAt whirSite rt S σ' (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv } ps d ∧
    GrindReady rt S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings { h with proof := pv } ps
      whirSite.frame d ∧
    PsKept S ps σ h.proof m σ' pv d ∧ rspOf d = rspOf m ∧ (∀ r ∈ whirSite.keep, reg d r = reg m r) ∧
    (∀ q, InRange (reg m .rbx) (24 * (x :: xs).length) q → d.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q) ∧
    ∀ b ∈ ({ h with proof := pv } : PsHeap).blocks, Apart (reg m .rbx) (24 * (x :: xs).length) b.1 b.2

omit [Kraken.Labels] in
/-- A walk that writes the return slot alone. -/
theorem limG_slot {env : Env} (h8 : 8 ≤ (rspOf m).toNat)
    (h0 : env.regions[0]? = some (Fragment.fragBase m, 7840)) {a : BitVec 64} (ha : InLim env limG a) :
    InRange (Fragment.fragBase m) 8 a := by
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have := (rspOf m).isLt
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
  obtain rfl := List.mem_singleton.mp hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  simp only at h3 h4
  rw [inRange_iff (by omega)]
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S S' Sa : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)}
  {h : PsHeap} {x : E} {xs : List E} {ps : BitVec 64} {m : MachineData}

/-- The walks' environment at a cut of the loop. -/
theorem cP_facts (h1 : SiteAt whirSite rt S σ sponge proof openings h ps m) (hS : 8 ≤ S) (k i ret : Nat) (x : E)
    {g : Nat → BitVec 64} (hge : g = ghosts m x ps) :
    ((cP i ret).envAt k g m).WFRo ∧ Match ((cP i ret).envAt k g m) (cP i ret).S m ∧
      ((cP i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, 7840) ∧
      ((cP i ret).envAt k g m).base 0 = Fragment.fragBase m ∧
      ∀ j, (Sym.var j).eval ((cP i ret).envAt k g m) = ghosts m x ps j := by
  have hreg : ((cP i ret).envAt k g m).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval ((cP i ret).envAt k g m) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : ((cP i ret).envAt k g m).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : ((cP i ret).envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  refine ⟨h1.wf hS hreg fun _ h2 => h2, ?_, h0, hb0, hv⟩
  refine Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => by simp [cP, cG] at hq)
    (fun q hq => by simp [cP, cG] at hq) (fun q hq => by simp [cP, cG] at hq) (fun q hq => by simp [cP, cG] at hq)
  · rcases List.mem_cons.mp hq with rfl | hq
    · show rspOf m = ((cP i ret).envAt k g m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact (saved_ghost hv q hq).symm
  · obtain rfl := List.mem_singleton.mp hw
    refine Eq.trans ?_ ((slot_byte h1.argPs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
    exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (7832 + i))) hb0

/-- **A call leaf whose callee's stops depend on its entry**: as `call_leafS`, the stop `Stp m` of a callee
entered at `m`, and `hstop` takes the continuation from the callee's returns (`RetOf`). -/
theorem call_leafD {env : Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R R0 : MachineState → Prop}
    {Stp : MachineData → MachineState → Prop} (hR0R_ : ∀ s, R0 s → R s)
    (hpc : Stop.Ok env k st (.call l i))
    (hspec : ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ RetOf Q m st ∨ Stp m st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R0 st')
    (hstop : ∀ s, Stp st.data s → (∀ r, RetOf Q st.data r → Eventually (step1 Host.exe) R0 r) →
      Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  have h1 : pc = Kraken.Labels.label! l := hpc.1
  subst h1
  have kont : ∀ r, RetOf Q m r → Eventually (step1 Host.exe) R0 r := fun r h =>
    cont r (h.1.trans hpc.2) h.2.1 h.2.2
  exact Eventually.bind (hspec m hP) fun st' h => h.elim (fun h => (kont st' h).mono hR0R_) fun hs => hstop st' hs kont

/-- **`add_scalar` at its call**, the stop a parameter: `hA` is the callee's contract with its stops
`Stp`; the run goes on from its return to `R` through `hR`, and from a stop through `hstop`. -/
theorem add_step {R R0 : MachineState → Prop} (hR0 : ∀ s, R0 s → R s)
    {Stp : RtState → Sponge → List UInt8 → List (List UInt8) → PsHeap → E → MachineData →
      MachineState → Prop}
    (hp : Placed code k)
    (hA : ∀ σ sponge proof openings h x m', AddScalarPre rt Sa σ sponge proof openings h x m' →
      Eventually (step1 Host.exe) (fun st ↦
        RetOf (AddScalarPost rt Sa σ sponge proof openings h x) m' st ∨ Stp σ sponge proof openings h x m' st)
        ⟨m', Kraken.Labels.label! addScalarSym⟩)
    (htb : sc.tbs 0 = tb)
    (hSa : addScalarStack Sa + 8 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (hm0 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h (x :: xs) ps m)
    (hR : ∀ st, st.pc = Host.addrOf (k + 7692) →
      (∃ σ' pv, Added rt S S' tb cell σ T p wp sc sponge proof openings h x xs ps m σ' pv st.data) →
      Eventually (step1 Host.exe) R0 st)
    (hstop : ∀ m' s, Stp σ sponge proof openings h x m' s →
      (∀ r, RetOf (AddScalarPost rt Sa σ sponge proof openings h x) m' r → Eventually (step1 Host.exe) R0 r) →
      Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 7687)⟩ := by
  have h1 := hm0.site
  have hSN := h1.rtPre.1.1
  have hrcO := rc_own hm0.ready
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hb0, hv⟩ := cP_facts h1 (by omega) k 7687 7692 x hge
  refine walk_then hp wA hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 7687)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wA_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwf l1).mono fun a ha => limG_slot (by omega) h0 ha
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsi : reg st1.data .rsi = reg m .rbx := (hm.regs _ _ l3).trans (hv 21)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cP 7687 7692).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hlen : 24 * (x :: xs).length = 24 + 24 * xs.length := by rw [List.length_cons]; omega
  -- the regions apart
  have hdj := hm0.apart
  have hdj' := hdj
  simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hdj'
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, d3, e⟩ := hdj'
  have hSF : ∀ {r : Region}, Apart (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) r.1 r.2 →
      Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 := fun h => by unfold Apart at h ⊢; omega
  have hX : NoWrap (reg m .rbx) 24 := by unfold NoWrap at a3 ⊢; omega
  have hXr : ∀ {r : Region}, Apart (reg m .rbx) (24 * (x :: xs).length) r.1 r.2 → Apart (reg m .rbx) 24 r.1 r.2 :=
    fun h => by unfold Apart at h ⊢; omega
  have hXl : ∀ {r : Region}, Apart r.1 r.2 (reg m .rbx) (24 * (x :: xs).length) → Apart r.1 r.2 (reg m .rbx) 24 :=
    fun h => by unfold Apart at h ⊢; omega
  have hW : NoWrap (rspOf m - BitVec.ofNat 64 S) S := by unfold NoWrap at a1 ⊢; omega
  have hdisj : Statement.TranscriptTier.Disjoint ((rspOf m - BitVec.ofNat 64 S, S) ::
      [(Statement.TranscriptTier.rcAddr, rcSize), (reg m .rbx, scalarSize)] ++ (ps, psSize) :: h.blocks) := by
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨⟨hW, a2, hX, a4, a5⟩, ⟨hSF (r := (_, _)) b1, hSF (r := (_, 24)) (hXl (r := (_, _)) b2), hSF (r := (_, _)) b3,
      fun b hb => hSF (b4 b hb)⟩, ⟨hXl (r := (_, _)) c1, c2, c3⟩,
      ⟨hXr (r := (_, _)) d1, fun b hb => hXr (d2 b hb)⟩, d3, e⟩
  have hown : NotOwned σ [(ps, psSize), (Statement.TranscriptTier.rcAddr, rcSize), (reg m .rbx, scalarSize)] := by
    rintro q ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1.own q ⟨(ps, psSize), by simp, hin⟩
    · exact hrcO q ⟨_, List.mem_singleton_self _, hin⟩
    · refine hm0.own q ⟨_, List.mem_singleton_self _, InRange.mono hin ?_⟩
      show 24 ≤ _
      omega
  have hcall := ps_call_pre (n := addScalarStack Sa) h1.rtPre h1.align hSa h1.psAt hdisj hown h1.gotPs
    (hm.df.trans h1.df) hrsp hk1 hs1
  have hslot : ∀ {r : Region}, NoWrap r.1 r.2 → Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 → ∀ q,
      InRange r.1 r.2 q → ¬ InRange (Fragment.fragBase m) 8 q := fun hr ha q hq hc => by
    have := slot_num (by omega) hc
    exact apart_not ha hW hr ((scratch_num hSN).mpr (by omega)) hq
  have hrc1 : RcAt st1.data.dmem := BytesAt.keep h1.rc hs1 fun i hi =>
    hslot a2 (hSF (r := (_, _)) b1) _ (inRange_add _ (by rwa [Init.length_rc] at hi))
  have hx1 : BytesAt st1.data.dmem (reg m .rbx) x.toBytes := by
    have hx0 : BytesAt m.dmem (reg m .rbx) x.toBytes := fun i hi => by
      have hsc : BytesAt m.dmem (reg m .rbx) (x.toBytes ++ scalarsBytes xs) := hm0.scalars
      have := hsc i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at this
    exact BytesAt.keep hx0 hs1 fun i hi =>
      hslot hX (hSF (r := (_, _)) (hXl (r := (_, _)) b2)) _
        (inRange_add _ (by rwa [NativeProver.Transcript.length_toBytes] at hi))
  refine call_leafD (Stp := Stp σ sponge proof openings h x) hR0 hpc1 (hA σ sponge proof openings h x)
    ⟨by rw [hrdi, hrsi]; exact hcall, hrc1, h1.ground,
    by rw [hrsi]; exact hx1⟩ (fun st2 hpc2 hsp2 hq => hR st2 hpc2 ?_) (hstop st1.data)
  unfold AddScalarPost at hq
  rw [hrdi] at hq
  obtain ⟨σ', pv, ht, hps, hno, hdf, hregs⟩ := trStep_of_grown hSN hSa hrsp hk1 hs1 hq
  have hrsp2 : rspOf st2.data = rspOf m := by
    rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  have hgr : (observed sponge x).ground = none := (AddRoot.observed_ground _ _).trans h1.ground
  have hmapX : Mapped m.dmem (reg m .rbx) (24 * (x :: xs).length) := by
    have := BytesAt.mapped hm0.scalars
    rwa [scalarsBytes_length] at this
  have hreg := region_step (F := whirSite.frame) (r := (reg m .rbx, 24 * (x :: xs).length)) ht
    (by show 0 < 24 * (x :: xs).length; omega) hmapX (fun q hq => hm0.own q ⟨_, List.mem_singleton_self _, hq⟩)
    (Disjoint.sublist (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)) hdj)
  refine ⟨σ', pv, siteAt_step h1 hrcO whir_ok.psSlot ht hps hno hdf hrsp2 hgr,
    grindReady_step htb hSN hSS hm0.ready ht hps hrsp2 hgr,
    TrStep.kept_all h1.rtPre.2.2.1 (fun b hb => blocks_live h1.psAt b (proof_block hb)) ht, hrsp2, fun r hr => ?_,
    hreg.1, hreg.2⟩
  refine (hregs r (whir_ok.keep r hr)).trans ?_
  obtain ⟨v, hrv⟩ : ∃ v, (r, v) ∈ savedG := by
    have : ∀ r ∈ whirSite.keep, ∃ q ∈ savedG, q.1 = r := by simp [savedG, whirSite]
    obtain ⟨q, hq, rfl⟩ := this r hr
    exact ⟨q.2, hq⟩
  exact (hm.regs _ _ (l5 _ hrv)).trans (saved_ghost hv _ hrv)

/-- **After a call**: the head again with one scalar less, or the exit. -/
theorem next_step (hp : Placed code k) (hS : 8 ≤ S)
    (hm0 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h (x :: xs) ps m) {σ' : RtState} {pv : VecHdr}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 7692))
    (hd : Added rt S S' tb cell σ T p wp sc sponge proof openings h x xs ps m σ' pv st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf m ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg st'.data r = reg m r) ∧ st'.data.df = false ∧
      ((xs = [] ∧ st'.pc = Host.addrOf (k + 7695)) ∨
        (st'.pc = Host.addrOf (k + 7687) ∧ PolyPre rt S S' tb cell σ' T p wp sc (observed sponge x)
          (proof ++ x.toBytes) openings { h with proof := pv } xs ps st'.data))) st := by
  obtain ⟨hsite, hready, -, hrsp, hregs, harr, hblk⟩ := hd
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts st.data x ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hb0, hv⟩ := cP_facts hsite hS k 7692 7692 x hge
  obtain ⟨l1, l2, l3, l4, l5⟩ := wB_ok
  have hlen : 24 * (x :: xs).length = 24 + 24 * xs.length := by rw [List.length_cons]; omega
  have hcnt : (reg st.data .r15).toNat = 24 + 24 * xs.length := by
    rw [hregs .r15 (by simp [whirSite]), hm0.count, hlen]
  have h28 : (Sym.var 28).eval ((cP 7692 7692).envAt k g st.data) = reg st.data .r15 := hv 28
  have h21 : (Sym.var 21).eval ((cP 7692 7692).envAt k g st.data) = reg st.data .rbx := hv 21
  have hlt := (reg st.data .r15).isLt
  have hsubN : ((BitVec.ofNat 64 18446744073709551592 : BitVec 64) + reg st.data .r15).toNat = 24 * xs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcnt]
    omega
  -- what both leaves share
  have hboth : ∀ st1 : MachineState, Match ((cP 7692 7692).envAt k g st.data) wB.S0 st1.data →
      st1.data.dmem = st.data.dmem ∧ rspOf st1.data = rspOf m ∧
        (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg st1.data r = reg m r) ∧ st1.data.df = false ∧
        reg st1.data .rbx = reg m .rbx + 24#64 ∧ (reg st1.data .r15).toNat = 24 * xs.length := fun st1 hm => by
    refine ⟨hm.dmem_eq_ro hwf wB_mem, ?_, fun r hr => ?_, hm.df.trans hsite.df, ?_, ?_⟩
    · refine (hm.regs _ _ l2).trans ?_
      show ((cP 7692 7692).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0, ← hrsp]
      exact BitVec.sub_add_cancel _ _
    · obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ∈ savedP, q.1 = r ∧ q ∈ savedG := by
        have : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], ∃ q ∈ savedP, q.1 = r ∧ q ∈ savedG := by simp [savedP, savedG]
        exact this r hr
      subst hq1
      exact ((hm.regs _ _ (l3 q hq)).trans (saved_ghost hv q hq2)).trans (hregs q.1 (saved_keep q hq2))
    · refine (hm.regs _ _ l4).trans ?_
      show 24#64 + (Sym.var 21).eval ((cP 7692 7692).envAt k g st.data) = _
      rw [h21, hregs .rbx (by simp [whirSite]), BitVec.add_comm]
    · have h2 : reg st1.data .r15 = BitVec.ofNat 64 18446744073709551592 + reg st.data .r15 := by
        refine (hm.regs _ _ l5).trans ?_
        show BitVec.ofNat 64 18446744073709551592 + (Sym.var 28).eval ((cP 7692 7692).envAt k g st.data) = _
        rw [h28]
      rw [h2, hsubN]
  have hcond : ∀ b, CondsOk ((cP 7692 7692).envAt k g st.data) [((SBool.cmp .eq .W64 (.bin .add .W64
      (.lit 18446744073709551592) (.var 28)) (.lit 0)).not, b)] → (b = true ↔ xs ≠ []) := fun b hc => by
    have h2 := hc.1
    change (!decide ((BitVec.ofNat 64 18446744073709551592 + (Sym.var 28).eval ((cP 7692 7692).envAt k g st.data)) =
      BitVec.ofNat 64 0)) = b at h2
    rw [h28] at h2
    have h3 : (BitVec.ofNat 64 18446744073709551592 + reg st.data .r15 = BitVec.ofNat 64 0) ↔ xs = [] := by
      rw [← BitVec.toNat_inj, hsubN, ← List.length_eq_zero_iff]
      simp
    rw [← h2]
    simp [h3]
  refine walk_then hp wB hwf ⟨trivial, trivial, trivial⟩ hpc hmatch
    ⟨fun st1 ⟨hm, hc, hpc1⟩ => ?_, fun st1 ⟨hm, hc, hpc1⟩ => ?_, trivial⟩
  · have hne := (hcond _ hc).mp rfl
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hboth st1 hm
    refine .done _ ⟨e1, e2, e3, e4, .inr ⟨hpc1, ?_⟩⟩
    have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
    have hdj := hm0.apart
    simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hdj
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, d3, e⟩ := hdj
    have hadd : (reg m .rbx + 24#64).toNat = (reg m .rbx).toNat + 24 := by
      unfold NoWrap at a3
      simp only [hlen] at a3
      exact toNat_add_ofNat _ 24 (by omega)
    have htail : ∀ q, InRange (reg m .rbx + 24#64) (24 * xs.length) q →
        InRange (reg m .rbx) (24 * (x :: xs).length) q :=
      fun q hq => by
        unfold NoWrap at a3
        simp only [hlen] at a3 ⊢
        rw [inRange_iff (by rw [hadd]; omega), hadd] at hq
        rw [inRange_iff (by omega)]
        omega
    refine ⟨?_, ?_, hne, e6, ?_, ?_, ?_⟩
    · exact siteAt_congr hsite e1 (e2.trans hrsp.symm) (e4.trans hsite.df.symm)
    · obtain ⟨⟨mc, q1, q2, q3⟩, q4⟩ := hready
      have hr' : rspOf st1.data = rspOf st.data := e2.trans hrsp.symm
      exact ⟨⟨mc, by rw [e1]; exact q1, by rw [hr']; exact q2, q3⟩, by rw [e1, hr']; exact q4⟩
    · rw [e5, e1]
      have hsc : BytesAt m.dmem (reg m .rbx) (x.toBytes ++ scalarsBytes xs) := hm0.scalars
      have h2 := BytesAt.drop hsc 24
      rw [List.drop_left' (NativeProver.Transcript.length_toBytes x)] at h2
      intro i hi
      refine (harr _ (htail _ (inRange_add _ ?_))).1.trans (h2 i hi)
      rwa [scalarsBytes_length] at hi
    · rw [e5]
      rintro q ⟨r, hr, hin⟩
      obtain rfl := List.mem_singleton.mp hr
      exact (harr q (htail q hin)).2
    · rw [e5, e2]
      have hsd := hsite.apart
      rw [hrsp] at hsd
      simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsd ⊢
      obtain ⟨⟨s1, s2, s3, s4⟩, ⟨t1, t2, t3⟩, ⟨u1, u2⟩, v1, v2⟩ := hsd
      have hR : ∀ {r : Region}, Apart r.1 r.2 (reg m .rbx) (24 * (x :: xs).length) →
          Apart r.1 r.2 (reg m .rbx + 24#64) (24 * xs.length) := fun h => by
        unfold Apart at h ⊢
        rw [hadd]
        omega
      have hL : ∀ {r : Region}, Apart (reg m .rbx) (24 * (x :: xs).length) r.1 r.2 →
          Apart (reg m .rbx + 24#64) (24 * xs.length) r.1 r.2 := fun h => by
        unfold Apart at h ⊢
        rw [hadd]
        omega
      refine ⟨⟨s1, s2, ?_, s3, s4⟩, ⟨t1, hR (r := (_, _)) b2, t2, t3⟩, ⟨hR (r := (_, _)) c1, u1, u2⟩,
        ⟨hL (r := (_, _)) d1, fun b hb => hL (hblk b hb)⟩, v1, v2⟩
      unfold NoWrap at a3 ⊢
      simp only [hlen] at a3
      rw [hadd]
      omega
  · have hnil : xs = [] := by
      by_contra hne
      exact absurd ((hcond _ hc).mpr hne) (by simp)
    obtain ⟨e1, e2, e3, e4, -, -⟩ := hboth st1 hm
    exact .done _ ⟨e1, e2, e3, e4, .inl ⟨hnil, hpc1⟩⟩

/-- **`grind` at its call** (7697), from the loop's exit. -/
theorem last_step {R R0 : MachineState → Prop} (hR0 : ∀ s, R0 s → R s)
    {Stp : RtState → Nat → BitVec 64 → BitVec 64 → Scratches → Sponge → List UInt8 → List (List UInt8) →
      PsHeap → MachineData → MachineState → Prop}
    (hp : Placed code k)
    (hG : ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
      ∀ m', GrindPre rt S' tb cell σ T p wp sc sponge proof openings h m' →
        Eventually (step1 Host.exe) (fun st ↦
          RetOf (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) m' st ∨
            Stp σ T p wp sc sponge proof openings h m' st) ⟨m', Kraken.Labels.label! grindSym⟩)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hS : 8 ≤ S) (hSS : S ≤ grindStack S' + 8) (h1 : SiteAt whirSite rt S σ sponge proof openings h ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m)
    (hR : ∀ st, st.pc = Host.addrOf (k + 7698) →
      PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h [] ps m st.data →
      Eventually (step1 Host.exe) R0 st)
    (hstop : ∀ m' s, Stp σ T p wp sc sponge proof openings h m' s →
      (∀ r, RetOf (GrindPost rt S' tb cell σ T p wp sc sponge proof openings h) m' r →
        Eventually (step1 Host.exe) R0 r) → Eventually (step1 Host.exe) R s) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 7695)⟩ := by
  have hSN := h1.rtPre.1.1
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m 0 ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hb0, hv⟩ := cP_facts h1 hS k 7695 7698 0 hge
  refine walk_then hp wE hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 7695)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wE_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwf l1).mono fun a ha => limG_slot (by omega) h0 ha
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cP 7695 7698).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hpsk := h1.psAt
  have ht : TrStep rt (scratch m S) ps h σ m.dmem σ h.proof st1.data.dmem := by
    have hslot : ∀ a, InRange (Fragment.fragBase m) 8 a → scratch m S a ∧ scratchRet m S a := fun a ha => by
      have := slot_num (by omega) ha
      have h2 : scratch m S a := (scratch_num hSN).mpr (by omega)
      exact ⟨h2, InRange.mono h2 (by omega)⟩
    refine ⟨rt.inv_frame σ _ _ h1.rtPre.2.1 fun q hq => hs1 q fun hc => h1.rtPre.2.2.2.1 q (hslot q hc).2 hq,
      LibcWitness.LiveApart.kept h1.rtPre.2.2.1 hk1,
      LibcWitness.GotSlots.frame h1.rtPre.2.2.2.2.1 fun l hl i hi => hs1 _ fun hc =>
        h1.rtPre.2.2.2.2.2 l hl i hi (hslot _ hc).2, ⟨rfl, rfl⟩, fun q hq => .inl hq, fun b => ?_, .inl rfl,
      fun q _ hq => hk1 q hq, hs1.mono fun q hq => .inr (.inr (.inl (hslot q hq).1))⟩
    by_cases hb : b ∈ h.proof.block 1
    · simp [hb, blocks_live hpsk b (proof_block hb)]
    · simp [hb]
  have hdj := h1.apart
  have hcall := ps_call_pre (n := S - 8) (E := []) h1.rtPre h1.align (by omega) hpsk (by
      simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons,
        List.mem_cons, forall_eq_or_imp] at hdj ⊢
      obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d, e⟩ := hdj
      refine ⟨⟨by unfold NoWrap at a1 ⊢; omega, a3, a4⟩, ⟨?_, fun b hb => ?_⟩, d, e⟩
      · unfold Apart at b2 ⊢; omega
      · have := b3 b hb
        unfold Apart at this ⊢; omega)
    (fun q ⟨r, hr, hin⟩ => h1.own q ⟨r, by simp only [List.mem_cons] at hr ⊢; tauto, hin⟩) h1.gotPs
    (hm.df.trans h1.df) hrsp hk1 hs1
  obtain ⟨⟨mc, hmem, hrspc, hrdic, hpre⟩, hfr⟩ := hg
  have hpre2 : GrindPre rt S' tb cell σ T p wp sc sponge proof openings h st1.data :=
    grindPre_step (W := scratch m S) (F := fun _ ↦ False) (pv := h.proof) htb hpre (by rw [hrdic, hmem]; exact ht)
      (fun q hq => .inl (scratch_grind hSN hSS hrspc hpre.1.2.2.1.1 hq)) (fun _ h => h.elim)
      (by rw [hrdic]; exact hcall.2.2.2.1) h1.ground (hm.df.trans h1.df) (hrsp.trans hrspc.symm)
      (hrdi.trans hrdic.symm)
  have hnil : scalarsBytes [] = [] := rfl
  refine call_leafD (Stp := Stp σ T p wp sc sponge proof openings h) hR0 hpc1
    (hG σ T p wp sc sponge proof openings h htb hoff) hpre2
    (fun st2 hpc2 hsp2 hq2 => hR st2 hpc2 ⟨st1.data, σ, h.proof,
      TrStep.kept_all h1.rtPre.2.2.1 (fun b hb => blocks_live hpsk b (proof_block hb)) ht, fun r hr => ?_,
      (hm.regs _ _ l3).trans (hv 19), hrdi, hrsp, ?_, ?_, ?_⟩) (hstop st1.data)
  · obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ∈ savedP, q.1 = r ∧ q ∈ savedG := by
      have : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], ∃ q ∈ savedP, q.1 = r ∧ q ∈ savedG := by simp [savedP, savedG]
      exact this r hr
    subst hq1
    exact (hm.regs _ _ (l5 q hq)).trans (saved_ghost hv q hq2)
  · rw [hnil, List.append_nil]
    exact hpre2
  · rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  · rw [hnil, List.append_nil]
    exact hq2

/-- **`add_scalar` at its call**, the stops as `AddScalarSpec` has them. -/
theorem add_step_atStop (hp : Placed code k) (hA : AddScalarSpec rt Sa) (htb : sc.tbs 0 = tb)
    (hSa : addScalarStack Sa + 8 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (hm0 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h (x :: xs) ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7692) ∧
      ∃ σ' pv, Added rt S S' tb cell σ T p wp sc sponge proof openings h x xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 7687)⟩ :=
  add_step (Stp := fun _ _ _ _ _ _ _ s => AtStop s) (fun _ h => h) hp
    (fun σ sponge proof openings h x m' hP => (hA σ sponge proof openings h x m' hP).mono fun _ h => h)
    htb hSa hSS hm0 (fun _ hpc hd => .done _ (.inl ⟨hpc, hd⟩)) fun _ _ hs _ => .done _ (.inr hs)

/-- **`grind` at its call**, the stops as `GrindSpec` has them. -/
theorem last_step_atStop (hp : Placed code k) (hG : GrindSpec rt S' tb cell off) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off)
    (hS : 8 ≤ S) (hSS : S ≤ grindStack S' + 8) (h1 : SiteAt whirSite rt S σ sponge proof openings h ps m)
    (hg : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7698) ∧
      PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h [] ps m st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 7695)⟩ :=
  last_step (Stp := fun _ _ _ _ _ _ _ _ _ _ s => AtStop s) (fun _ h => h) hp
    (fun σ T p wp sc sponge proof openings h htb hoff m' hP =>
      (hG σ T p wp sc sponge proof openings h htb hoff m' hP).mono fun _ h => h)
    htb hoff hS hSS h1 hg (fun _ hpc hq => .done _ (.inl ⟨hpc, hq⟩)) fun _ _ hs _ => .done _ (.inr hs)

/-- `PolyPost` of the scalars left, after a call and the jump back. -/
theorem post_cons {σ' : RtState} {pv : VecHdr} {d d' m' : MachineData}
    (hd : Added rt S S' tb cell σ T p wp sc sponge proof openings h x xs ps m σ' pv d) (e1 : d'.dmem = d.dmem)
    (e2 : rspOf d' = rspOf m) (e3 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg d' r = reg m r)
    (hq : PolyPost rt S S' tb cell σ' T p wp sc (observed sponge x) (proof ++ x.toBytes) openings
      { h with proof := pv } xs ps d' m') :
    PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h (x :: xs) ps m m' := by
  obtain ⟨c, σ2, pv2, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hq
  have hk := hd.2.2.1
  have hk' : PsKept S ps σ h.proof m σ' pv d' :=
    ⟨fun q b1 b2 b3 b4 b5 => by rw [e1]; exact hk.byte q b1 b2 b3 b4 b5, hk.live, hk.threads⟩
  have hb : proof ++ scalarsBytes (x :: xs) = proof ++ x.toBytes ++ scalarsBytes xs :=
    (List.append_assoc proof x.toBytes (scalarsBytes xs)).symm
  exact ⟨c, σ2, pv2, hk'.trans a1 e2, fun r hr => (a2 r hr).trans (e3 r hr), a3, a4, by rw [a5, e2],
    by rw [hb]; exact a6, a7.trans e2, by rw [hb]; exact a8⟩

/-- **The loop of `add_scalar` and the `grind` after it** (7687 to 7698): every scalar observed and appended, then the
proof of work, or a stop in the allocator, given the contracts of `add_scalar` and `grind`. What the body owes at 7687
is `PolyPre`. -/
theorem poly_spec (hp : Placed code k) (hA : AddScalarSpec rt Sa) (hG : GrindSpec rt S' tb cell off)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSa : addScalarStack Sa + 8 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (h1 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7698) ∧
      PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 7687)⟩ := by
  induction xs generalizing σ sponge proof h m with
  | nil => exact absurd rfl h1.ne
  | cons x xs ih =>
    refine (add_step_atStop hp hA htb hSa hSS h1).bind fun st h2 => ?_
    rcases h2 with ⟨hpc, σ', pv, hd⟩ | h2
    swap
    · exact .done _ (.inr h2)
    refine (next_step hp (by omega) h1 hpc hd).bind fun st' ⟨e1, e2, e3, e4, h3⟩ => ?_
    obtain ⟨d', pc'⟩ := st'
    simp only at e1 e2 e3 e4 h3
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
    · have hr' : rspOf d' = rspOf st.data := e2.trans hd.2.2.2.1.symm
      obtain ⟨⟨mc, q1, q2, q3⟩, q4⟩ := hd.2.1
      refine (last_step_atStop hp hG htb hoff (by omega) hSS (siteAt_congr hd.1 e1 hr' (e4.trans hd.1.df.symm))
        ⟨⟨mc, by rw [e1]; exact q1, by rw [hr']; exact q2, q3⟩, by rw [e1, hr']; exact q4⟩).mono fun st2 h4 => ?_
      exact h4.imp_left fun h5 => ⟨h5.1, post_cons hd e1 e2 e3 h5.2⟩
    · exact (ih h3).mono fun st2 h4 => h4.imp_left fun h5 => ⟨h5.1, post_cons hd e1 e2 e3 h5.2⟩


end

#guard_axioms poly_spec

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
