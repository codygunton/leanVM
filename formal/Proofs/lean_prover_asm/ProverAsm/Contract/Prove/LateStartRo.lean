module

public import ProverAsm.Contract.Prove.LateStart
public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# The commitment's precondition where two read-only tables may share bytes

A linker may give equal read-only tables one address. Then `CommitLink` and `CommitPre` are false (`commitLink_not`, `commitPre_not`), since both ask that the tables are apart from each other. Nobody writes the tables, so this is not needed. Here are the
two without it:

- **`CommitLinkRo`**: the jobs' vtables and the round constants are pairwise apart, each table is apart from them, and all are apart from the two vtables of a thread's start. `CommitLink.ro`: `CommitLink` gives it;
- **`CommitPreRo`**: `CommitPre` with `RegionsRo` in the place of `Regions`. **`commitPre_iff`**: `CommitPre` is `CommitPreRo` and that the tables are pairwise apart. No other clause differs;
- **`LateState.commitPreRo`**: `CommitPreRo` at 2658 from `CommitLinkRo`.

What each table holds is in `TablesAt`, a clause of both. So two tables with a common byte have the same value there.

**Not said**: that `commit_keeping` meets its contract from `CommitPreRo`. `CommitSpec`, in `Bridge`, has `CommitPre`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables RodataSafe)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (startLoc commitRo msgR)
open LeanVM.Parameters

@[expose] public section

/-- The vtables of the commitment's jobs, and the round constants. -/
abbrev jobRo [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]

/-- **The linked file's part, where two tables may share bytes**: `jobRo`'s regions are pairwise apart, each of the commitment's tables is apart from them, and all are apart from the two vtables that a pool's thread reads at its start. -/
def CommitLinkRo [Kraken.Labels] : Prop :=
  jobRo.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2) ∧ (∀ t ∈ tableRegions commitTables, ∀ r ∈ jobRo, Apart t.1 t.2 r.1 r.2) ∧
    ∀ r ∈ commitRo, ∀ v ∈ ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)), Apart r.1 r.2 v.1 v.2

/-- **`CommitPre` where two tables may share bytes** (`RegionsRo`). The other clauses are those of `CommitPre`. -/
def CommitPreRo [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : CommitLoc) (msg : List K) (m : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m
  let rs := (loc.msg m, 8 * msg.length) :: loc.results m ++ tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]
  let rw := (loc.msg m, 8 * msg.length) :: loc.results m ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
  FragmentFrame σ pool wp cell T sc S loc.frameBytes (rs ++ loc.frame m) m ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧ ProverAsm.Statement.TablesAt m S commitTables ∧
    VtablesAt m.dmem (commitVtables ++ transformVtables) ∧ ClaimOnceVtableAt m.dmem ∧ ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    KsAt m.dmem (loc.msg m) msg ∧ loc.msgLen m = msg.length ∧ 6 < logN ∧ 1 ≤ ρ ∧ logN - 6 + ρ ≤ 57 ∧
    (∃ nLanes, msg.length = nLanes * 2 ^ (logN - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) ∧
    RegionsRo σ m S rw (tableRegions commitTables) ∧ (∀ r ∈ loc.results m, Mapped m.dmem r.1 r.2) ∧
    (∀ r ∈ loc.frame m, Mapped m.dmem r.1 r.2) ∧ RegionsApart (loc.frame m) rs ∧
    ScratchPre T sc (rs ++ loc.frame m) ∧ PanicFree S (rs ++ loc.frame m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) ∧
    HoleUnmapped m.dmem

end

public section

variable {cold : Option Nat}
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σe : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches} {me m : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64}
  {cap : Nat} {r : BitVec 64 × Nat} {msg : List K} {cp : Nat}

/-- **`CommitLink` gives `CommitLinkRo`.** -/
theorem CommitLink.ro (h : CommitLink) : CommitLinkRo := by
  obtain ⟨h1, -, h3⟩ := List.pairwise_append.mp h
  have h1 : (tableRegions commitTables ++ jobRo).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := by
    rw [← List.append_assoc]
    exact h1
  exact ⟨(List.pairwise_append.mp h1).2.1, (List.pairwise_append.mp h1).2.2, h3⟩

/-- **`Regions` of a list with the tables in it is `RegionsRo` and that the tables are pairwise apart.** -/
theorem regions_iff_ro {A B ts : List (BitVec 64 × Nat)} :
    Regions σ m S (A ++ ts ++ B) ↔ RegionsRo σ m S (A ++ B) ts ∧ ts.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  constructor
  · rintro ⟨hall, hpw⟩
    obtain ⟨hAt, hB, hAtB⟩ := List.pairwise_append.mp hpw
    obtain ⟨hA, ht, hAT⟩ := List.pairwise_append.mp hAt
    refine ⟨⟨⟨fun r hr ↦ hall r ?_, List.pairwise_append.mpr ⟨hA, hB, fun a ha b hb ↦ hAtB a (List.mem_append_left _ ha) b hb⟩⟩,
      fun t h ↦ hall t (List.mem_append_left _ (List.mem_append_right _ h)), fun t h r hr ↦ ?_⟩, ht⟩
    · exact (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    · exact (List.mem_append.mp hr).elim (fun hr ↦ ProverAsm.Commit.X64.Apart.symm (hAT r hr t h)) (hAtB t (List.mem_append_right _ h) r)
  · rintro ⟨h, ht⟩
    obtain ⟨hA, hB, hAB⟩ := List.pairwise_append.mp h.pw
    refine ⟨fun r hr ↦ h.entry ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hA, ht, fun a ha t htt ↦
      h.cross' (List.mem_append_left _ ha) htt⟩, hB, fun r hr b hb ↦ ?_⟩⟩
    · simp only [List.mem_append] at hr ⊢
      rcases hr with (h | h) | h <;> simp only [h, true_or, or_true]
    · exact (List.mem_append.mp hr).elim (fun hr ↦ hAB r hr b hb) fun hr ↦ h.cross hr (List.mem_append_right _ hb)

/-- **`CommitPre` is `CommitPreRo` and that the tables are pairwise apart.** -/
theorem commitPre_iff {loc : CommitLoc} : CommitPre rt S σ T pool wp cell sc loc msg m ↔ CommitPreRo rt S σ T pool wp cell sc loc msg m ∧
    (tableRegions commitTables).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have e := regions_iff_ro (σ := σ) (m := m) (S := S) (A := (loc.msg m, 8 * msg.length) :: loc.results m) (B := jobRo) (ts := tableRegions commitTables)
  rw [← List.append_assoc, ← List.append_assoc] at e
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, (e.mp h17).1, h18⟩, (e.mp h17).2⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩, h⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, e.mpr ⟨h17, h⟩, h18⟩

/-- **What the pool's threads only read is in none of the commitment's read-only objects.** -/
theorem CommitLinkRo.threadRo_off (hc : CommitLinkRo) (hl : LinkOk proveImageAll) {q : BitVec 64} (hq : ThreadRo q) : ¬ InRegions commitRo q := fun ⟨r, hr, hx⟩ ↦ by
  have hro := commitRo_readOnly hr
  have hnw : NoWrap r.1 r.2 := hl.noWrap r (List.mem_append_left _ (commitRo_fixed hr))
  have hnwf : ∀ {s : BitVec 64 × Nat}, s ∈ proveImageAll.fixed → NoWrap s.1 s.2 := fun hs ↦ hl.noWrap _ (List.mem_append_left _ hs)
  rcases hq with (⟨l, hl', hq⟩ | hq | hq) | ⟨l, hl', hq⟩
  · exact Fragment.not_apart hnw (hnwf (got_fixed (threadSyms_mem l hl'))) hx hq
      (hl.gotOff r (List.mem_append_left _ hro) l (List.mem_append_left _ (threadSyms_mem l hl')))
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.1)) hx hq (hc.2.2 r hr _ List.mem_cons_self)
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.2)) hx hq (hc.2.2 r hr _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact Fragment.not_apart (hnwf (tls_fixed (threadIndex_mem l hl'))) hnw hq hx (hl.tlsOff l (threadIndex_mem l hl') r hro)

/-- **The commitment's regions, where two tables may share bytes.** -/
theorem LateState.commit_regionsRo (H : LateState rt me S σ T pool wp cell sc msg cp m) (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLinkRo) :
    RegionsRo σ m S ((msgR m msg :: startLoc.results m) ++ jobRo) (tableRegions commitTables) := by
  have ok := fun {r} hr ↦ H.commit_ok h (r := r) hr
  have hro : ∀ {r}, r ∈ jobRo → r ∈ commitRo := fun hr ↦ by
    show _ ∈ tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]
    rw [List.append_assoc]
    exact List.mem_append_right _ hr
  have htab : ∀ {t}, t ∈ tableRegions commitTables → t ∈ commitRo := fun ht ↦ List.mem_append_left _ (List.mem_append_left _ ht)
  have hres : ∀ {r}, r ∈ startLoc.results m → ∀ q, InRange r.1 r.2 q → Fragment.InFrag m 2888 q := fun hr q hq ↦ by
    rw [results_eq] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact H.frame.inFrag_slot (resSlots_ok.1 s hs).2.1 hq
  -- the message and the results are apart from the read-only regions
  have hX : ∀ r ∈ msgR m msg :: startLoc.results m, ∀ r' ∈ commitRo, Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' ↦ by
    refine (ok (List.mem_append_left _ hr)).apart (ok (List.mem_append_right _ hr')) fun q hq hx ↦ ?_
    have hf : FixedByte q := ⟨r', commitRo_fixed hr', hx⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_fixed hq hf
    · exact (H.image.stack q hf).2 (hres hr q hq)
  have item : ∀ r ∈ (msgR m msg :: startLoc.results m) ++ commitRo, OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (Statement.Commit.off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr ↦
    have hk := ok hr
    ⟨hk.offStack H.rt.1, fun i hi ↦ hk.own _ (inRange_offset hi), hk.got⟩
  refine ⟨⟨fun r hr ↦ item r ((List.mem_append.mp hr).elim (List.mem_append_left _) fun hr ↦ List.mem_append_right _ (hro hr)), List.pairwise_append.mpr
    ⟨List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩, hc.1, fun r hr r' hr' ↦ hX r hr r' (hro hr')⟩⟩, fun t ht ↦ item t (List.mem_append_right _ (htab ht)),
    fun t ht r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ ProverAsm.Commit.X64.Apart.symm (hX r hr t (htab ht))) (hc.2.1 t ht r)⟩
  · exact (ok (List.mem_append_left _ List.mem_cons_self)).apart (ok (List.mem_append_left _ (List.mem_cons_of_mem _ hr))) fun q hq hx ↦ H.msg_frame hq (hres hr q hx)
  · rw [results_eq]
    refine List.pairwise_map.mpr (resSlots_ok.2.1.imp_of_mem fun {s s'} hs hs' hd ↦ ?_)
    obtain ⟨-, h2, h3⟩ := resSlots_ok.1 s hs
    obtain ⟨-, h2', h3'⟩ := resSlots_ok.1 s' hs'
    exact slots_apart H.frame.2.1 h2 h2' h3 h3' hd

/-- What the threads only read is in none of the regions of `CommitPreRo`. -/
theorem LateState.commit_roRo (H : LateState rt me S σ T pool wp cell sc msg cp m) (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLinkRo) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : ThreadRo q) (hr : r ∈ (msgR m msg :: startLoc.results m) ++ commitRo) (hx : InRange r.1 r.2 q) : False := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact H.msg_fixed hx (threadRo_fixed hq)
    · rw [results_eq] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact List.not_mem_nil ((H.frame.sharedApart.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self (H.frame.inFrag_slot (resSlots_ok.1 s hs).2.1 hx))
  · exact hc.threadRo_off h.link hq ⟨r, hr, hx⟩

/-- The frame with the regions of `CommitPreRo` and the slots that the commitment writes. -/
theorem LateState.commit_frameRo (H : LateState rt me S σ T pool wp cell sc msg cp m) (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLinkRo) :
    FragmentFrame σ pool wp cell T sc S 2888 (((msgR m msg :: startLoc.results m) ++ commitRo) ++ startLoc.frame m) m := by
  refine frame_with H.frame (fun q hq ⟨r, hr, hx⟩ ↦ ?_) fun hT q hq r hr hx ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_ok h hr).shared q hx hq
    · exact H.frag_shared (H.frm_in hr hx) hq
  · rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_roRo h hc hT hq hr hx).elim
    · exact absurd ((H.frame.sharedApart.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self (H.frm_in hr hx)) List.not_mem_nil

/-- **`CommitPreRo` at 2658.** `hc`, `hw`: the linked file. -/
theorem LateState.commitPreRo (H : LateState rt me S σ T pool wp cell sc msg cp m) (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hc : CommitLinkRo)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) : CommitPreRo rt S σ T pool wp cell sc startLoc msg m := by
  obtain ⟨⟨z1, z2, z3, z4, z5⟩, z6⟩ := H.sizes.clauses H.rate.1 H.rate.2
  have e := commitRs_eq (m := m) (msg := msg)
  have hF := H.commit_frameRo h hc
  have hpan := H.panic h
  have hreg := H.commit_regionsRo h hc
  have hfa : RegionsApart (startLoc.frame m) ((msgR m msg :: startLoc.results m) ++ commitRo) := fun q hq ↦ H.frm_off hq
  have hscr : ProverAsm.Statement.Commit.X64.ScratchPre T sc (((msgR m msg :: startLoc.results m) ++ commitRo) ++ startLoc.frame m) := fun q hq ⟨r, hr, hx⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact (H.commit_ok h hr).scratch q hx hq
    · exact (H.frame.byte (H.frm_in hr hx)).2 hq
  have hfm : ∀ r ∈ startLoc.frame m, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦ H.frame.isSome H.rt.1 H.eight (H.frm_in hr (inRange_offset hi))
  have hrm : ∀ r ∈ startLoc.results m, Mapped m.dmem r.1 r.2 := fun r hr i hi ↦ (H.commit_ok h (List.mem_append_left _ (List.mem_cons_of_mem _ hr))).some _ (inRange_offset hi)
  have hcl := (H.file h).slot (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) claim_mem
  have hrc := ((H.file h).table _ rc_mem).1
  rw [← e] at hF hpan hfa hscr
  rw [← List.append_assoc] at hreg
  exact ⟨H.df, H.align, hF, H.rt, H.ready, ⟨H.live, z6⟩, H.tables h (fun t ht ↦ commitTables_mem ht) commitTables_pos,
    H.vtables h commitSlots commitVtables_sub, ⟨hcl, hw⟩, hrc, H.ks, z1, z2, z3, z4, z5, hreg, hrm, hfm, hfa, hscr, hpan, H.safe h, H.hole⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.CommitLink.ro
#guard_axioms ProverAsm.Contract.Prove.EntryImage.commitPre_iff
#guard_axioms ProverAsm.Contract.Prove.EntryImage.LateState.commitPreRo
