module

public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
public import ProverX64V3Clmul.Execute.ExecOnce.Inv2
public import ProverAsm.Model.End.ProgramLaws
import ProverX64V3Clmul.Execute.SegWalk.Kit.Loop
import ProverX64V3Clmul.Execute.SegWalk.Callees
import ProverX64V3Clmul.Execute.SegWalk.Handler
import ProverX64V3Clmul.Execute.SegRun.Frame
import ProverX64V3Clmul.Execute.WalkMem.Bridge
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The plan in memory (x86-64)

`PlanSrc R d pl cp ids mk at' ph`: the plan's words at `pl`, its index table `at'`, its lists, their hints and marks
`mk`, the hints' stream numbers `ids`, the program's ops and sites: every byte among the shared reads `R`. For a plan
whose lists are these (`PlanLists`) it gives the kit's `PlanShared` in every memory that agrees on `R`
(`PlanSrc.shared`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverAsm.Model.End (ReadsIn OpIn HintIn)
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **The plan's bytes in `d`**, all among `R`. -/
structure PlanSrc (R : BitVec 64 → Prop) (d : DataMem) (pl : BitVec 64) (cp : Compiled) (ids : List Nat)
    (mk : Nat → Option Nat) (at' : List Nat) (ph : PlanHdr) : Prop where
  atPtr : WordAt d (pl + 8#64) 8 ph.atp.toNat
  atLen : WordAt d (pl + 16#64) 8 cp.prog.size
  listsPtr : WordAt d (pl + 32#64) 8 ph.lists.toNat
  listsLen : WordAt d (pl + 40#64) 8 ph.nLists
  streamsPtr : WordAt d (pl + 56#64) 8 ph.streams.toNat
  streamsLen : WordAt d (pl + 64#64) 8 ph.nStreams
  program : WordAt d (pl + 72#64) 8 ph.program.toNat
  hdr : NoWrap (pl + 8#64) 72 ∧ ReadsIn R (pl + 8#64) 72
  atv : ph.atv = fun pc ↦ at'.getD pc 0
  nl : ph.nLists = cp.hints.length
  ns : ph.nStreams = ids.length
  ats : AtOk d ph.atp cp.prog.size at'
  atsR : NoWrap ph.atp (4 * cp.prog.size) ∧ ReadsIn R ph.atp (4 * cp.prog.size)
  list : ∀ j (hj : j < cp.hints.length), WordAt d (ph.lists + BitVec.ofNat 64 (32 * j)) 8 (ph.lhp j).toNat ∧
    WordAt d (ph.lists + BitVec.ofNat 64 (32 * j + 8)) 8 cp.hints[j].2.length ∧
    WordAt d (ph.lists + BitVec.ofNat 64 (32 * j + 16)) 8 (ph.lfirst j) ∧
    WordAt d (ph.lists + BitVec.ofNat 64 (32 * j + 24)) 4 (markWord (mk j)) ∧
    ph.lfirst j + cp.hints[j].2.length ≤ ids.length ∧ ∀ m, mk j = some m → m < 2 ^ 32 - 1
  listsR : NoWrap ph.lists (32 * cp.hints.length) ∧ ReadsIn R ph.lists (32 * cp.hints.length)
  hint : ∀ j (hj : j < cp.hints.length), ∀ i (hi : i < cp.hints[j].2.length),
    HintIn R d (ph.lhp j + BitVec.ofNat 64 (40 * i)) cp.hints[j].2[i]
  idsW : ∀ q (hq : q < ids.length), WordAt d (ph.streams + BitVec.ofNat 64 (4 * q)) 4 ids[q]
  idsR : NoWrap ph.streams (4 * ids.length) ∧ ReadsIn R ph.streams (4 * ids.length)
  opsPtr : WordAt d (ph.program + 8#64) 8 ph.ops.toNat
  opsLen : WordAt d (ph.program + 16#64) 8 cp.prog.size
  progR : NoWrap (ph.program + 8#64) 16 ∧ ReadsIn R (ph.program + 8#64) 16
  op : ∀ i (hi : i < cp.prog.size), OpIn d (ph.ops + BitVec.ofNat 64 (48 * i)) cp.prog[i]
  opsR : NoWrap ph.ops (48 * cp.prog.size) ∧ ReadsIn R ph.ops (48 * cp.prog.size)
  sites : SegWalk.SitesAt d ph.program
  sitesR : ∀ q, SegWalk.sitesFoot d ph.program q → R q

/-- **The bytes that the kit's shared plan reads**, of the plan's in `d`, are among `R`. The names of the hints are not. -/
structure PlanReads (R : BitVec 64 → Prop) (d : DataMem) (pl : BitVec 64) (cp : Compiled) (ids : List Nat) (ph : PlanHdr) : Prop where
  hdr : ReadsIn R (pl + 8#64) 72
  ats : ReadsIn R ph.atp (4 * cp.prog.size)
  lists : ReadsIn R ph.lists (32 * cp.hints.length)
  hint : ∀ j (hj : j < cp.hints.length), ∀ i (hi : i < cp.hints[j].2.length), ReadsIn R (ph.lhp j + BitVec.ofNat 64 (40 * i)) 40 ∧
    ∀ p, hintRefs d (ph.lhp j + BitVec.ofNat 64 (40 * i)) cp.hints[j].2[i] p → R p
  ids : ReadsIn R ph.streams (4 * ids.length)
  prog : ReadsIn R (ph.program + 8#64) 16
  ops : ReadsIn R ph.ops (48 * cp.prog.size)
  sites : ∀ q, SegWalk.sitesFoot d ph.program q → R q

/-- **The lists of `plan`** are `cp`'s hints by the index table `at'`, each hint with its stream number of `ids`. -/
structure PlanLists (cp : Compiled) (ids : List Nat) (mk : Nat → Option Nat) (at' : List Nat) (first : Nat → Nat)
    (plan : Plan) : Prop where
  prog : plan.prog = cp.prog
  none : ∀ pc < cp.prog.size, plan.lists pc = none → at'.getD pc 0 = 0
  some : ∀ pc l, plan.lists pc = some l → ∃ j, ∃ hj : j < cp.hints.length, at'.getD pc 0 = j + 1 ∧
    l = ⟨cp.hints[j].2.zip ((ids.drop (first j)).take cp.hints[j].2.length), mk j⟩

end

public section

/-- A range inside one that does not wrap does not wrap. -/
private theorem noWrap_in {a : BitVec 64} {M o n : Nat} (h : NoWrap a M) (ho : o + n ≤ M) :
    NoWrap (a + BitVec.ofNat 64 o) n := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le (a.toNat + o % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le o (2 ^ 64)
  omega

private theorem reads_in {R : BitVec 64 → Prop} {a : BitVec 64} {M o n : Nat} (h : ReadsIn R a M) (ho : o + n ≤ M) :
    ReadsIn R (a + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

variable {R T : BitVec 64 → Prop} {d d' : DataMem}

/-- They are among the reads of the plan. -/
theorem PlanSrc.reads {pl : BitVec 64} {cp : Compiled} {ids : List Nat} {mk : Nat → Option Nat} {at' : List Nat} {ph : PlanHdr}
    (h : PlanSrc R d pl cp ids mk at' ph) : PlanReads R d pl cp ids ph where
  hdr := h.hdr.2
  ats := h.atsR.2
  lists := h.listsR.2
  hint j hj i hi := ⟨(h.hint j hj i hi).2.2.2.2.1, (h.hint j hj i hi).2.2.2.2.2.1⟩
  ids := h.idsR.2
  prog := h.progR.2
  ops := h.opsR.2
  sites := h.sitesR

/-- A word inside a range of reads moves. -/
private theorem word_in {a : BitVec 64} {M o n v : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) n v) (hR : ReadsIn R a M)
    (ho : o + n ≤ M) (hag : ∀ p, R p → d'.get? p = d.get? p) : WordAt d' (a + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ hag _ (reads_in hR ho i hi)

/-- The bytes a hint points to are the same in memory that agrees on its own 40. -/
theorem hintRefs_back {a : BitVec 64} {h : RHint} {p : BitVec 64}
    (hag : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) (hp : hintRefs d' a h p) :
    hintRefs d a h p := by
  cases h
  case allocArm =>
    obtain ⟨sp, len, h1, h2, h3⟩ := hp
    refine ⟨sp, len, h1.of_agree fun i hi ↦ ?_, h2.of_agree fun i hi ↦ ?_, h3⟩
    · have := hag (24 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact this.symm
    · have := hag (32 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact this.symm
  all_goals exact hp

/-- **A hint's fields move** to memory that agrees on its 40 bytes and on what they point to. -/
theorem hintFields_move {a : BitVec 64} {h : RHint} (hh : hintFields d a h)
    (hag : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (href : ∀ p, hintRefs d a h p → d'.get? p = d.get? p) : hintFields d' a h := by
  have F : SegWalk.Kit.hintAt40 d a h → SegWalk.Kit.hintAt40 d' a h := fun h40 ↦ SegWalk.Kit.hintAt40_frame h40 hag
  cases h
  case allocArm ptr sel sizes =>
    obtain ⟨h1, h2, p, h3, h4, h5, h6, h7⟩ := hh
    have W : ∀ {o n v : Nat}, WordAt d (a + BitVec.ofNat 64 o) n v → o + n ≤ 40 →
        WordAt d' (a + BitVec.ofNat 64 o) n v := fun hw ho ↦ hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hag _ (by omega)
    have hs : ∀ i < 4 * sizes.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦
      href _ ⟨p.toNat, sizes.length, h3, h4, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact inRange_add hi⟩
    refine ⟨W (o := 4) h1 (by decide), W (o := 8) h2 (by decide), p, W (o := 24) h3 (by decide),
      W (o := 32) h4 (by decide), fun i hi ↦ ?_, h6, fun i hi ↦ (h7 i hi).of_agree fun k hk ↦ ?_⟩
    · rw [hs i hi]
      exact h5 i hi
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs _ (by omega)
  all_goals exact F hh

private theorem mapped_move {a : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hag : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : Mapped d' a n := fun i hi ↦ by
  rw [hag i hi]
  exact h i hi

private theorem word0 {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  h.of_agree hag

/-- **A hint moves**, its bytes among the reads `T`. The name is not carried. -/
theorem hintIn_move_at {a : BitVec 64} {h : RHint} (hh : HintIn R d a h) (hr : ReadsIn T a 40 ∧ ∀ p, hintRefs d a h p → T p)
    (hag : ∀ p, T p → d'.get? p = d.get? p) :
    WordAt d' a 4 (hintTag h) ∧ hintFields d' a h ∧ Mapped d' a 40 ∧ NoWrap a 40 ∧ ReadsIn T a 40 ∧
      ∀ p, hintRefs d' a h p → T p := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hh
  obtain ⟨h5, h6⟩ := hr
  have hg : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ hag _ (h5 i hi)
  exact ⟨word0 h1 fun i hi ↦ hg i (by omega), hintFields_move h2 hg fun p hp ↦ hag p (h6 p hp), mapped_move h3 hg, h4,
    h5, fun p hp ↦ h6 p (hintRefs_back hg hp)⟩

/-- **A hint moves**, its bytes among the reads. The name is not carried. -/
theorem hintIn_move {a : BitVec 64} {h : RHint} (hh : HintIn R d a h) (hag : ∀ p, R p → d'.get? p = d.get? p) :
    WordAt d' a 4 (hintTag h) ∧ hintFields d' a h ∧ Mapped d' a 40 ∧ NoWrap a 40 ∧ ReadsIn R a 40 ∧
      ∀ p, hintRefs d' a h p → R p :=
  hintIn_move_at hh ⟨hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩ hag

/-- **The kit's shared plan for fewer reads `T`**, in every memory `d'` that agrees with `d` on them. -/
theorem PlanSrc.shared_at {pl : BitVec 64} {cp : Compiled} {ids : List Nat} {mk : Nat → Option Nat} {at' : List Nat}
    {ph : PlanHdr} {plan : Plan} (h : PlanSrc R d pl cp ids mk at' ph) (r : PlanReads T d pl cp ids ph) (hL : PlanLists cp ids mk at' ph.lfirst plan)
    (hn : 0 < cp.prog.size) (hf : cp.prog.size < 2 ^ 32) (hm : cp.prog.size + 2 < ProverAsm.Model.Hints.maxIndex)
    (hag : ∀ p, T p → d'.get? p = d.get? p) : PlanShared T d' pl plan ph := by
  obtain ⟨prog, pmf, lists, streams⟩ := plan
  obtain rfl : prog = cp.prog := hL.prog
  have W : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt d (pl + 8#64 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (pl + 8#64 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ word_in hw r.hdr ho hag
  have W' : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt d (pl + BitVec.ofNat 64 (8 + o)) 8 v →
      WordAt d' (pl + BitVec.ofNat 64 (8 + o)) 8 v := fun ho hw ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hw ⊢
    exact W ho hw
  have hlen : ∀ j (hj : j < cp.hints.length), (cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take
      cp.hints[j].2.length)).length = cp.hints[j].2.length := fun j hj ↦ by
    have := (h.list j hj).2.2.2.2.1
    rw [List.length_zip, List.length_take, List.length_drop]
    omega
  -- The list of a pc.
  have key : ∀ pc l, lists pc = some l → ∃ j, ∃ hj : j < cp.hints.length, ph.atv pc = j + 1 ∧
      l.hints = cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take cp.hints[j].2.length) ∧
      l.mark = mk j := fun pc l hl ↦ by
    obtain ⟨j, hj, h1, rfl⟩ := hL.some pc l hl
    exact ⟨j, hj, by rw [h.atv]; exact h1, rfl, rfl⟩
  have fst : ∀ j (hj : j < cp.hints.length) i
      (hi : i < (cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take cp.hints[j].2.length)).length),
      ∃ hi' : i < cp.hints[j].2.length, ∃ hq : ph.lfirst j + i < ids.length,
      (cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take cp.hints[j].2.length))[i] =
        (cp.hints[j].2[i], ids[ph.lfirst j + i]) := fun j hj i hi ↦ by
    have hi' : i < cp.hints[j].2.length := hlen j hj ▸ hi
    have := (h.list j hj).2.2.2.2.1
    exact ⟨hi', by omega, by rw [List.getElem_zip, List.getElem_take, List.getElem_drop]⟩
  have hO : ∀ i (hi : i < cp.prog.size), ∀ k < 48, T (ph.ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 k) :=
    fun i hi k hk ↦ reads_in r.ops (by omega) k hk
  refine
    { layout :=
        { atPtr := W' (o := 0) (by decide) h.atPtr
          atLen := W' (o := 8) (by decide) h.atLen
          listsPtr := W' (o := 24) (by decide) h.listsPtr
          listsLen := W' (o := 32) (by decide) h.listsLen
          streamsPtr := W' (o := 48) (by decide) h.streamsPtr
          streamsLen := W' (o := 56) (by decide) h.streamsLen
          program := W' (o := 64) (by decide) h.program
          opsPtr := word0 h.opsPtr fun i hi ↦ hag _ (r.prog i (by omega))
          opsLen := word0 h.opsLen fun i hi ↦ hag _ ?_
          atEntry := fun pc hpc ↦ ⟨?_, ?_⟩
          ops := fun i hi ↦ ?_
          nonempty := hn
          fits := hf }
      sites := h.sites.of_foot fun q hq ↦ hag q (r.sites q hq)
      sitesReads := fun q hq ↦ r.sites q (SegWalk.sitesFoot_of_agree (fun q hq ↦ hag q (r.sites q hq)) hq)
      hints := fun pc l hl i hi ↦ ?_
      sids := fun pc l hl i hi ↦ ?_
      refs := fun pc l hl i hi p hp ↦ ?_
      ops := fun i (hi : i < cp.prog.size) ↦ ⟨noWrap_in h.opsR.1 (by omega), hO i hi⟩
      ats := fun pc (hpc : pc < cp.prog.size) ↦ ⟨noWrap_in h.atsR.1 (by omega), reads_in r.ats (by omega)⟩
      lists := fun i hi ↦ ?_
      prog := ⟨h.progR.1, r.prog⟩
      size := hm
      hdr := ⟨h.hdr.1, r.hdr⟩ }
  · have := reads_in r.prog (o := 8) (n := 8) (by decide) i hi
    rwa [BitVec.add_assoc (ph.program)] at this
  · have hpc' : pc < cp.prog.size := hpc
    rw [h.atv]
    exact word_in (h.ats pc hpc) r.ats (by omega) hag
  · dsimp only
    split
    · next hl => rw [h.atv]; exact hL.none pc hpc hl
    · next l hl =>
      obtain ⟨j, hj, e1, e2, e3⟩ := key pc l hl
      have hjs : ph.atv pc - 1 = j := by omega
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.list j hj
      have L' : ∀ {o n v : Nat}, o + n ≤ 32 → WordAt d (ph.lists + BitVec.ofNat 64 (32 * j + o)) n v →
          WordAt d' (ph.lists + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) n v := fun ho hw ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact word_in hw r.lists (by omega) hag
      refine ⟨by omega, by rw [h.nl]; omega, ?_⟩
      rw [hjs]
      refine
        { ptr := word_in a1 r.lists (by omega) hag
          len := ?_
          firstW := L' (o := 16) (by decide) a3
          fits := by rw [e2, hlen j hj, h.ns]; exact a5
          hint := fun i hi ↦ ?_
          mark := by rw [e3]; exact L' (o := 24) (by decide) a4
          markLt := fun m hm' ↦ a6 m (e3 ▸ hm') }
      · rw [e2, hlen j hj]
        exact L' (o := 8) (by decide) a2
      · have hi0 : i < (cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take cp.hints[j].2.length)).length := by
          rw [← e2]
          exact hi
        obtain ⟨hi', hq, e⟩ := fst j hj i hi0
        have e' : l.hints[i] = (cp.hints[j].2[i], ids[ph.lfirst j + i]) := by
          rw [← e]
          congr 1
        obtain ⟨b1, b2, b3, -⟩ := hintIn_move_at (h.hint j hj i hi') (r.hint j hj i hi') hag
        rw [e']
        exact ⟨b1, b2, b3, word_in (h.idsW _ hq) r.ids (by omega) hag⟩
  · obtain ⟨b1, b2, b3⟩ := h.op i hi
    have hg : ∀ k < 48, d'.get? (ph.ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 k) =
        d.get? (ph.ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 k) := fun k hk ↦ hag _ (hO i hi k hk)
    exact ⟨word0 b1 fun k hk ↦ hg k (by omega), mapped_move b2 hg, SegWalk.Kit.opFields_frame b3 hg⟩
  · obtain ⟨j, hj, e1, e2, -⟩ := key pc l hl
    rw [show ph.atv pc - 1 = j by omega]
    obtain ⟨hi', -, -⟩ := fst j hj i (by rw [← e2]; exact hi)
    obtain ⟨-, -, -, b4, b5, -⟩ := hintIn_move_at (h.hint j hj i hi') (r.hint j hj i hi') hag
    exact ⟨b4, b5⟩
  · obtain ⟨j, hj, e1, e2, -⟩ := key pc l hl
    rw [show ph.atv pc - 1 = j by omega]
    obtain ⟨-, hq, -⟩ := fst j hj i (by rw [← e2]; exact hi)
    exact ⟨noWrap_in h.idsR.1 (by omega), reads_in r.ids (by omega)⟩
  · obtain ⟨j, hj, e1, e2, -⟩ := key pc l hl
    rw [show ph.atv pc - 1 = j by omega] at hp
    have hi0 : i < (cp.hints[j].2.zip ((ids.drop (ph.lfirst j)).take cp.hints[j].2.length)).length := by
      rw [← e2]
      exact hi
    obtain ⟨hi', hq, e⟩ := fst j hj i hi0
    have e' : l.hints[i] = (cp.hints[j].2[i], ids[ph.lfirst j + i]) := by
      rw [← e]
      congr 1
    rw [e'] at hp
    exact (hintIn_move_at (h.hint j hj i hi') (r.hint j hj i hi') hag).2.2.2.2.2 p hp
  · rw [h.nl] at hi
    exact ⟨noWrap_in h.listsR.1 (by omega), reads_in r.lists (by omega)⟩

/-- **The kit's shared plan**, in every memory `d'` that agrees with `d` on the reads. -/
theorem PlanSrc.shared {pl : BitVec 64} {cp : Compiled} {ids : List Nat} {mk : Nat → Option Nat} {at' : List Nat}
    {ph : PlanHdr} {plan : Plan} (h : PlanSrc R d pl cp ids mk at' ph) (hL : PlanLists cp ids mk at' ph.lfirst plan)
    (hn : 0 < cp.prog.size) (hf : cp.prog.size < 2 ^ 32) (hm : cp.prog.size + 2 < ProverAsm.Model.Hints.maxIndex)
    (hag : ∀ p, R p → d'.get? p = d.get? p) : PlanShared R d' pl plan ph :=
  h.shared_at h.reads hL hn hf hm hag

#guard_axioms PlanSrc.shared_at
#guard_axioms PlanSrc.shared

end

end ProverX64V3Clmul.Execute.ExecOnce
