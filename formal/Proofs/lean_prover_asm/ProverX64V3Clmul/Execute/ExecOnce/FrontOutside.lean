module

public import ProverX64V3Clmul.Execute.ExecOnce.FrontSame
public import ProverX64V3Clmul.Execute.ExecOnce.BuildOutside
public import ProverX64V3Clmul.Shim.ExecuteJoin.OffCode
import ProverX64V3Clmul.Execute.ExecOnce.ListBeside
import Elf.X64.Sym.Cfg.Step1
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Heavy

/-!
# A call of Prove before the build's start: no wrong arrival outside the dispatches (x86-64)

**`front_outside`**: if an execution `r` of Prove is, at the place `l` and inside no dispatch of the pool, at the address of the build's start (118), of one of the build's three cuts (1856, 2009, 2656), or of Prove's return (`WrongPlace`), then by `l` it was at the build's start with its facts (`BuildStart`), or
Prove returned with its facts (`EarlyBack`, `LateBack`), or `r` was at a stop (`RunStop`), or `start` got no random bytes (`StartRefusedAt`). So a run that comes to such an address with no claim, and stops later, does not meet a text that names the later stop.

**How**: `front_on_trace` holds for each host. It is taken at the host that stands still at `r l` (`standHost`), for the execution that is `r` up to the first place with this state and stays there. That execution has an end, and each of its places is one of `r` up to `l`.

**Premises**: those of `prove_build_on`; the C library's answers (`LibraryAnswers`); that what Prove runs beside its own code and the dispatches passes neither the address nor `drain`'s entry (`PassesProve`); and that the return address is not in the prover's code nor in the C library's.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced ListPlacedBut MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Layout.X64.Frag (FrontPlaced backSites)
open ProverAsm.Runtime.Hrk (LeafSite CallAt EntropyAt)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt)
open ProverX64V3Clmul.Shim.ExecuteJoin (OffCode)
open ProverX64V3Clmul.Prove (CpuProveExecution.code)

@[expose] public section

/-- **An address that Prove comes to only at its end or from the build's start on**: the build's start (118), the build's three cuts (1856, 2009, 2656), and Prove's return address. -/
def WrongPlace [Host] (b : ProverX64V3Clmul.Shim.Ctx) (cd : Nat) (a : Int64) : Prop := a = retOf b.m0 ∨ ∃ n ∈ [118, 1856, 2009, 2656], a = Host.addrOf (cd + n)

/-- **What a call of Prove runs beside its own code and the pool's dispatches passes no wrong place** (`WrongPlace`), **nor `drain`'s entry.** With Prove's own code that leaves the dispatches, of which nothing is asked.

- `passes`: the setups of `TOPOLOGY` and of `POOL`, the stub of `__tls_get_addr`, `getenv` and the functions for random bytes, for one address at a time (`PassesProve`);
- `code`, `library`: Prove's return address is not in the prover's code, and is no address of the C library. -/
structure PassesFront [Host] (b : ProverX64V3Clmul.Shim.Ctx) (cd : Nat) (tb : BitVec 64) (off : Nat) (r : Nat → MachineState) (e : BitVec 64) (V : ProverAsm.Runtime.Hrk.Seen) : Prop where
  passes : ∀ a, WrongPlace b cd a → PassesProve (fun q ↦ q = a ∨ q = Kraken.label! drainLabel) b.rt tb off r e V
  code : OffCode (retOf b.m0)
  library : ¬ Host.library.entry (retOf b.m0)

end

/-! ## Random bytes on the execution that stays -/

section
variable {H' H : Host} {r u : Nat → MachineState} {n : Nat}

/-- The requests that stand on the execution that stays from `n` on stand on `r`, if no request returns to the address where it stays. -/
private theorem callAt_stays (hs : SameLabels H H') (hu : ∀ j, u j = r (min j n)) {A A' : Kraken.Label → Int64 → Prop} (hA : ∀ l x, A' l x → A l x ∧ x ≠ (r n).pc) {p k : Nat} {l : Kraken.Label} {m m' : MachineData} (h : @CallAt H' u p k A' l m m') : @CallAt H r (min p n) (min k n) A l m m' := by
  obtain ⟨h1, i, j, h2, h3, h4, h5, h6⟩ := h
  rw [hu] at h5 h6
  have hj : j < n := Nat.lt_of_not_le fun h ↦ (hA _ _ h1).2 (by rw [Nat.min_eq_right h] at h6; rw [h6])
  rw [Nat.min_eq_left (Nat.le_of_lt hj)] at h6
  rw [Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans h3 hj)), hs.inst] at h5
  exact ⟨(hA _ _ h1).1, i, j, Nat.le_trans (Nat.min_le_left _ _) h2, h3, Nat.lt_min.2 ⟨h4, hj⟩, h5, h6⟩

private theorem refused_stays {b : ProverX64V3Clmul.Shim.Ctx} {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} {k : Nat} (hs : SameLabels H H') (hu : ∀ j, u j = r (min j n))
    (c1 : ∀ k, @Placed H' ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k → @Placed H ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k) (c2 : ∀ k, @Placed H' ProverX64V3Clmul.Runtime.FileOpenC.code k → @Placed H ProverX64V3Clmul.Runtime.FileOpenC.code k)
    (off : ∀ kh ko l x, @Placed H ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh → @Placed H ProverX64V3Clmul.Runtime.FileOpenC.code ko → @LeafSite H kh ko l x → x ≠ (r n).pc) (h : @StartRefusedAt H' b V e u k) : @StartRefusedAt H b V e r (min k n) := by
  obtain ⟨a, h, m, mh, h1, h2, h3, h4, h5⟩ := h
  have mo : ∀ {i j : Nat}, i ≤ j → min i n ≤ min j n := fun h ↦ Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) h, Nat.min_le_right _ _⟩
  rw [hu, hs.inst] at h3
  refine ⟨min a n, min h n, m, mh, mo h1, mo h2, h3, h4, ?_⟩
  have le : ∀ {kh ko : Nat}, @Placed H ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh → @Placed H ProverX64V3Clmul.Runtime.FileOpenC.code ko → ProverAsm.Runtime.Hrk.Seen.Le (@ProverAsm.Runtime.Hrk.Seen.placed H' V u h (@LeafSite H' kh ko) k) (@ProverAsm.Runtime.Hrk.Seen.placed H V r (min h n) (@LeafSite H kh ko) (min k n)) :=
    fun {kh ko} g1 g2 ↦ ProverAsm.Runtime.Hrk.sat_mono fun _ _ _ ↦ callAt_stays hs hu fun l x hx ↦ by
      have e : @LeafSite H' kh ko l x = @LeafSite H kh ko l x := by
        unfold LeafSite
        simp only [hs.addr]
      rw [e] at hx
      exact ⟨hx, off _ _ _ _ g1 g2 hx⟩
  cases h5 with
  | fatal code openC entry pc ret cause =>
    rw [hu, hs.inst] at entry pc
    rw [hu, hs.addr] at ret
    exact .fatal (c1 _ code) (c2 _ openC) entry pc ret (cause.mono (le (c1 _ code) (c2 _ openC)))
  | device code openC entry pc ret cause =>
    rw [hu, hs.inst] at entry pc
    rw [hu, hs.addr] at ret
    rw [hs.inst] at cause
    exact .device (c1 _ code) (c2 _ openC) entry pc ret (cause.mono (le (c1 _ code) (c2 _ openC)))

/-- An execution that stays at one state asks for no random bytes again and again: a return has another RSP than its call. -/
private theorem endless_stays [Host] {b : ProverX64V3Clmul.Shim.Ctx} {e : BitVec 64} {k : Nat} (hu : ∀ j, u j = r (min j n)) : ¬ StartEndlessAt b e u k := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩
  obtain ⟨i, hi, -, _, c, d, j, hij, -, -, h1, h2, h3, -⟩ := h n
  rw [hu, Nat.min_eq_right hi] at h1
  rw [hu, Nat.min_eq_right (Nat.le_trans hi (Nat.le_of_lt hij)), h1] at h2
  have h4 : c = d := congrArg (·.data) h2
  subst h4
  have : (0#64) = 8#64 := by
    have := congrArg (· - rspOf c) h3
    simp at this
  exact absurd this (by decide)

end

/-! ## The code at the host that stands still -/

section
variable {H : Host} {cd kd : Nat} {a : Int64} {r : Nat → MachineState} {p l : Nat} {b : ProverX64V3Clmul.Shim.Ctx}

private theorem apart_comm {F G : List Directive} (h : apart F G = true) : apart G F = true := by
  unfold apart at h ⊢
  split at h
  · next h1 h2 => rw [h2, h1]; simpa [Bool.and_comm] using h
  · cases h

/-- What of a function keeps it off a wrong place: no instruction of it is there. -/
private theorem off_wrong (hp : @Placed H CpuProveExecution.code cd) (ho : @OffCode H (retOf b.m0)) (ha : @WrongPlace H b cd a) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) (h1 : apart f.2 CpuProveExecution.code = true)
    {k : Nat} (h : @Placed H f.2 k) : ¬ @InBody H k f.2.length a := by
  rcases ha with rfl | ⟨n, hn, rfl⟩
  · exact fun ⟨j, hj, _, e⟩ ↦ ho f hf k h j hj e
  · obtain ⟨e, hn⟩ : ∃ e, (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp
    exact off_site (offOk_mk h1 (cut_at hp hn).1.2 (Nat.le_refl _)) h hp

private theorem listed {i j : Nat} {dir : List (String × Program)} {f : String × Program} (h1 : ProverAsm.Statement.X64.proverDirs[i]? = some dir) (h2 : dir[j]? = some f) : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain :=
  List.mem_append_left _ (List.mem_flatten.2 ⟨dir, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩)

/-- **All the code of the run up to the build's start is placed at the host that stands still at a wrong place.** -/
private theorem code_stand (hl : @ListPlaced H) (hm : @MorePlaced H) (hp : @Placed H CpuProveExecution.code cd) (hkd : @Placed H ProverX64V3Clmul.Pool.ParallelDrain.code kd) (ho : @OffCode H (retOf b.m0)) (ha : @WrongPlace H b cd a) :
    (∀ {i j k : Nat} {dir : List (String × Program)} {f : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[i]? = some dir → dir[j]? = some (f, F) → (i, j) ≠ (8, 10) → (i, j) ≠ (9, 1) → @Placed H F k →
        @Placed (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) F k) ∧
      @ListPlacedBut (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) ∧ @MorePlaced (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) ∧
      @FrontPlaced (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) cd := by
  have C := @drain_at H _ hkd
  obtain ⟨hdl, d0, dx, -⟩ := C
  have offD : ¬ @InBody H cd CpuProveExecution.code.length (@Kraken.label! (@instLabelsOfHost H) drainLabel) := hdl ▸ off_site (offOk_mk dx d0 (Nat.le_refl _)) hp hkd
  have op : ∀ {F : List Directive} {k : Nat}, ¬ @InBody H k F.length a → apart F ProverX64V3Clmul.Pool.ParallelDrain.code = true → @Placed H F k → @Placed (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) F k := fun h1 h2 h ↦
    standHost_placed (h.mask fun q hq hz he ↦ he.elim (fun he ↦ h1 ⟨q, hq, hz, Eq.symm he⟩) fun he ↦ off_site (offOk_mk h2 d0 (Nat.le_refl _)) h hkd ⟨q, hq, hz, (Eq.symm hdl).trans (Eq.symm he)⟩)
  have main : ∀ {i j k : Nat} {dir : List (String × Program)} {l' : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[i]? = some dir → dir[j]? = some (l', F) → (i, j) ≠ (8, 10) → (i, j) ≠ (9, 1) → @Placed H F k →
      @Placed (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) F k := fun h1 h2 h3 h4 h ↦ op (off_wrong hp ho ha (listed h1 h2) (list_beside h1 h2 h3 h4).1 h) (list_beside h1 h2 h3 h4).2 h
  refine ⟨main, @ListPlacedBut.mk (standHost H (· = a) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) fun h1 h2 h3 h4 ↦ ?_, fun f hf ↦ ?_, ?_⟩
  · exact (hl _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩)).imp fun _ ↦ main h1 h2 h3 h4
  · exact (hm f hf).imp fun _ h ↦ op (off_wrong hp ho ha (List.mem_append_right _ hf) (main_beside hf).1 h) (main_beside hf).2 h
  · rcases ha with rfl | ⟨n, hn, rfl⟩
    · exact @Placed.front (standHost H (· = retOf b.m0) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r p l) _ (op (fun ⟨j, hj, _, e⟩ ↦ ho _ (listed (i := 9) (j := 1) rfl rfl) cd hp j hj e) dx hp)
    · obtain ⟨e, hn, hb⟩ : ∃ e, (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)] ∧ e ∈ backSites := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> simp [backSites]
      obtain ⟨⟨⟨i, hi⟩, -⟩, haddr⟩ := cut_at hp hn
      have hlen : e < CpuProveExecution.code.length := (List.getElem?_eq_some_iff.1 hi).1
      have hze : 0 < Host.layout.size (cd + e) := NativeRustcX64.Sym.instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 e hlen).trans (List.getElem?_eq_getElem hlen).symm).trans hi)
      refine ⟨e, hb, @placedBut_masked H _ _ _ (@AtBad H fun x ↦ x = @Host.addrOf H (cd + n) ∨ x = @Kraken.label! (@instLabelsOfHost H) drainLabel) _ hp _ hi (.inl haddr) fun j hj hne hz he ↦ ?_⟩
      rcases he with he | he
      · exact hne (Nat.add_left_cancel (addr_unique hz hze (Eq.trans he haddr.symm)))
      · exact offD ⟨j, hj, hz, Eq.symm he⟩

/-- A wrong place is no address of the C library, and not `drain`'s entry. -/
private theorem wrong_noLib (hp : @Placed H CpuProveExecution.code cd) (hkd : @Placed H ProverX64V3Clmul.Pool.ParallelDrain.code kd) (ho : @OffCode H (retOf b.m0)) (hr : ¬ H.library.entry (retOf b.m0)) (ha : @WrongPlace H b cd a) :
    ¬ H.library.entry a ∧ @Kraken.label! (@instLabelsOfHost H) drainLabel ≠ a := by
  have C := @drain_at H _ hkd
  obtain ⟨hdl, d0, dx, -⟩ := C
  rcases ha with rfl | ⟨n, hn, rfl⟩
  · exact ⟨hr, fun h ↦ ho _ (listed (i := 8) (j := 10) rfl rfl) kd hkd 0 (by decide +kernel) (h.symm.trans hdl)⟩
  · obtain ⟨e, hn⟩ : ∃ e, (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨⟨⟨i, hi⟩, -⟩, haddr⟩ := cut_at hp hn
    have hlen : e < CpuProveExecution.code.length := (List.getElem?_eq_some_iff.1 hi).1
    have hze : 0 < Host.layout.size (cd + e) := NativeRustcX64.Sym.instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 e hlen).trans (List.getElem?_eq_getElem hlen).symm).trans hi)
    exact ⟨haddr ▸ instr_noLib hp hi, fun h ↦ off_site (offOk_mk dx d0 (Nat.le_refl _)) hp hkd ⟨e, hlen, hze, hdl.symm.trans (h.trans haddr.symm)⟩⟩

omit H in
private theorem sites_ok : (([33, 68, 142].all fun i ↦ siteOk ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code i && decide (i < ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code.length)) &&
    (siteOk ProverX64V3Clmul.Runtime.FileOpenC.code 95 && decide (95 < ProverX64V3Clmul.Runtime.FileOpenC.code.length))) = true := by heavy_decide

/-- No request for random bytes returns to a wrong place. -/
private theorem site_off (hp : @Placed H CpuProveExecution.code cd) (ho : @OffCode H (retOf b.m0)) (ha : @WrongPlace H b cd a) {kh ko : Nat} {l : Kraken.Label} {x : Int64} (g1 : @Placed H ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh)
    (g2 : @Placed H ProverX64V3Clmul.Runtime.FileOpenC.code ko) (h : @LeafSite H kh ko l x) : x ≠ a := by
  have key : ∀ {i j k q : Nat} {dir : List (String × Program)} {l' : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[i]? = some dir → dir[j]? = some (l', F) → (i, j) ≠ (8, 10) → (i, j) ≠ (9, 1) → @Placed H F k →
      siteOk F q = true → q < F.length → @Host.addrOf H (k + q) ≠ a := fun {i j k q dir l' F} h1 h2 h3 h4 hF hq hl e ↦ by
    rcases ha with rfl | ⟨n, hn, rfl⟩
    · exact ho _ (listed h1 h2) k hF q hl e.symm
    · obtain ⟨e', hn⟩ : ∃ e, (n, e) ∈ [(118, 119), (1856, 1856), (2009, 2010), (2656, 2656)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> simp
      obtain ⟨⟨⟨i, hi⟩, -⟩, haddr⟩ := cut_at hp hn
      have hlen : e' < CpuProveExecution.code.length := (List.getElem?_eq_some_iff.1 hi).1
      have hze : 0 < Host.layout.size (cd + e') := NativeRustcX64.Sym.instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 e' hlen).trans (List.getElem?_eq_getElem hlen).symm).trans hi)
      exact off_site (offOk_mk (apart_comm (list_beside h1 h2 h3 h4).1) hq (Nat.le_refl _)) hp hF ⟨e', hlen, hze, e.trans haddr.symm⟩
  have S := sites_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at S
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩, a7, a8⟩ := S
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact key (i := 4) (j := 25) rfl rfl (by decide) (by decide) g1 a1 a2
  · exact key (i := 4) (j := 25) rfl rfl (by decide) (by decide) g1 a3 a4
  · exact key (i := 4) (j := 25) rfl rfl (by decide) (by decide) g1 a5 a6
  · exact key (i := 10) (j := 10) rfl rfl (by decide) (by decide) g2 a7 a8

end

/-! ## The theorem -/

public section

private theorem poolSpec_of [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitEnds rt S tb off) : PoolInitSpec rt S tb off :=
  poolInitSpec_iff.2 fun σ T m hm ↦ (h σ T m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **A wrong place at `l` outside the dispatches comes after the build's start, or after an end of the call.** -/
theorem front_outside {md : SegMode} (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hA : LibraryAnswers b.rt b.rt.budget tb)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- What is no dispatch passes no wrong place.
    {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hP : PassesFront b cd tb off r e V) (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem)
    -- The wrong place.
    {l : Nat} (hw : WrongPlace b cd (r l).pc) (hn : ¬ InDispatch b.rt b.rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off r 0 l) :
    (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ i1 ≤ l ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) ∨
      ∃ i ≤ l, EarlyBack C₀ b tb off M x (r i) ∨
        (∃ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
        RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd (r i) ∨ StartRefusedAt b V e r i := by
  classical
  obtain rfl := I.cellEq
  obtain ⟨hP, ho, hrl⟩ := hP
  obtain ⟨kd, hkd⟩ := drain_placed hl
  have hD := (drain_at hkd).2.2.2
  obtain ⟨hB, hBD⟩ := wrong_noLib hcd hkd ho hrl hw
  have hB' : ∀ a, a = (r l).pc → ¬ H.library.entry a := fun _ h ↦ h ▸ hB
  have P := hP _ hw
  have hnl : ∃ j, r j = r l := ⟨l, rfl⟩
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, n ≤ l ∧ r n = r l ∧ ∀ j < n, r j ≠ r l := ⟨Nat.find hnl, Nat.find_min' hnl rfl, Nat.find_spec hnl, fun _ ↦ Nat.find_min hnl⟩
  obtain ⟨u, hu⟩ : ∃ u : Nat → MachineState, ∀ j, u j = r (min j n) := ⟨_, fun _ ↦ rfl⟩
  have hu' : u = fun j ↦ r (min j n) := funext hu
  have u0 : u 0 = r 0 := by rw [hu, Nat.zero_min]
  have b1 := B.build
  have b2 := B.worker
  have hs : SameLabels H (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) := ⟨standHost_labels, standHost_addrOf⟩
  obtain ⟨c0, c1, c2, c3⟩ := code_stand (r := r) (p := 0) (l := l) hl hm hcd hkd ho hw
  have ht : @Trace (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) u := hu' ▸ standHost_trace (B := (· = (r l).pc)) (D := Kraken.label! drainLabel) hr rfl hn1 hn2 hn3
  have hOn : ∃ kO, @Placed (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) ProverX64V3Clmul.Isa.OnceCall.code kO := @ListPlacedBut.at_ (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) c1 4 27 _ _ _ rfl rfl (by decide) (by decide)
  obtain ⟨kO, hOn⟩ := hOn
  have hB2 : @ProveLibraryDf (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off :=
    @ProveLibraryDf.mk (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) _ _ _ _ _ _ _ (standHost_contracts hB' hD hBD B.contracts (by omega) hA P hn hOn) (standHost_df hB' hD hA P) B.build B.layout B.once B.worker
  have hN := standHost_setups (p := 0) (l := l) hB' hD hr hbase B.df P
  have hL := standHost_random (p := 0) (l := l) hB' hD P (n := n) (congrArg (·.pc) hn2)
  have back : ∀ {F : Program} {k : Nat}, noData F = true → @Placed (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) F k → Placed F k := fun hF h ↦ @placed_unmask H (@AtBad H fun a ↦ a = (r l).pc ∨ a = Kraken.label! drainLabel) _ _ _ hF h
  have I' := legalCall_there (H' := (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l)) hs (fun _ h ↦ back (by decide +kernel) h) I
  have hpl' : @Placed (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) ExecuteExecuteOnce.code k := c0 (i := 2) (j := 8) rfl rfl (by decide) (by decide) hpl
  have hks' : @Placed (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) SegmentsRun.code ks := c0 (i := 2) (j := 67) rfl rfl (by decide) (by decide) hks
  have hp' : @Placed (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k := c0 (i := 9) (j := 10) rfl rfl (by decide) (by decide) hp
  have K := @front_on_trace (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) b x R tb (tb + addrOf workerIdDtpoffLabel) off Sw S Sc cd k ks M t Block C₀ szs secs sp sq sv ex md hmd c1 c2 hp' c3 hpl' hks' (by rw [hs.inst]; exact L) (by rw [hs.inst]; exact E) (by rw [hs.inst]; exact hlk) (by rw [hs.inst]; exact hxo) (by rw [hs.inst]; exact hT0)
    hB2 (standHost_profile hB' hD P) h1 h2 h3 I' (by rw [hs.inst]; exact hMx) hv hρ hex Rp hparts u ht (by rw [u0]; exact hbase) (by rw [u0, h0, hs.addr]) _ _ (fun _ ↦ hN) V e (by rw [hu']; exact hL) (by rw [hs.inst]; exact hmask)
  have le : ∀ i, min i n ≤ l := fun i ↦ Nat.le_trans (Nat.min_le_right _ _) hn1
  rcases K with ⟨i0, i1, σ, M', hold, a, hle, h⟩ | ⟨i, h⟩ | ⟨i, program, m1, y, es, a1, a2, h⟩ | ⟨i, h⟩ | ⟨i, h | h⟩
  · rw [hu, hu] at h
    exact .inl ⟨_, _, σ, M', hold, a, Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) hle, Nat.min_le_right _ _⟩, le i1, buildStart_back hs (.of_extra (execCode_of_listPlaced hl).2.2) h⟩
  · rw [hu] at h
    exact .inr ⟨_, le i, .inl (earlyBack_back hs I hxo h)⟩
  · rw [hu] at h
    exact .inr ⟨_, le i, .inr (.inl ⟨program, m1, y, es, a1, a2, lateBack_back hs I hxo h⟩)⟩
  · rw [hu] at h
    exact .inr ⟨_, le i, .inr (.inr (.inl (RunStop.on (frontStop_back hs id (fun _ _ _ ↦ runsBy_stand) (fun S hS ↦ (B.df.topology.up hS).init.spec fun _ h ↦ h) (fun S hS ↦ poolSpec_of (B.df.pool.up hS)) h))))⟩
  · refine .inr ⟨_, le i, .inr (.inr (.inr (refused_stays hs hu (fun _ h ↦ back (by decide +kernel) h) (fun _ h ↦ back (by decide +kernel) h) (fun _ _ _ _ g1 g2 hx ↦ site_off hcd ho (hn2 ▸ hw) g1 g2 hx) h)))⟩
  · exact absurd h (@endless_stays r u n (standHost H (· = (r l).pc) (@Kraken.label! (@instLabelsOfHost H) drainLabel) r 0 l) b e i hu)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.front_outside
