module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Fresh
import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
import ProverAsm.Heavy

/-!
# What the call keeps of its entry, in a context that starts later (x86-64)

`EntryPre.fresh`: at a point of the call (`Sofar`), what the later parts take from the entry holds of the context that starts there (`Ctx.fresh`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem OffTable ConstArea inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {W W' : BitVec 64 → Prop} {d : DataMem} {q : BitVec 64}

/-- **A read-only byte that is static at the entry** is static where the new context starts. -/
theorem Static.fresh (hs : Static c q) (so : Sofar c σ lv tb d) (hq : RoByte c q) : Static (c.fresh σ lv tb d W') q := by
  have ⟨h1, h2, h3⟩ := Sofar.static so hs
  exact ⟨h1, h2, h3, (so.image q hq).2.1⟩

/-- **What the call keeps of its entry holds where a new context starts.** `so`: that point of the call; `hE`: the call's environment is the one of
`execute_once`; `hW'`: no dispatch from there on writes the read-only regions; `hsh`: the plan there, as at the entry. -/
theorem EntryPre.fresh (hpre : EntryPre c) (so : Sofar c σ lv tb d) (hE : c.E = topoEnv W) (hW' : ∀ q, InRegions statRegions q → ¬ W' q)
    (hsh : ∃ ph, c.K.Shared d (reg c.m0 .rsi) c.plan c.prog ph ∧ WordAt d (reg c.m0 .rdx + 728#64) 8 ph.program.toNat) :
    EntryPre (c.fresh σ lv tb d W') := by
  have hla := so.apart
  have ht := (so.table _ hpre.table.1).1
  have hI : SegRunImage d := hpre.image.of_agree fun q hq ↦ (so.image q (.inl hq)).2.2
  have img : ∀ {q}, InRegions segRunImageRegions q → Static (c.fresh σ lv tb d W') q := fun hq ↦ (hpre.imageStat _ hq).fresh so (.inl hq)
  have iRo : ∀ {r}, r ∈ roData → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have iCo : ∀ {r}, r ∈ constRegs → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have iEr : ∀ {r}, r ∈ errConstRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have iRu : ∀ {r}, r ∈ ProverAsm.Statement.tableRegions runRoData → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_right _ hr)
  have area : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions → ConstArea c.σ0 c.m0 (c.S + segRunFrame) a n →
      ConstArea σ (c.virt d) (c.S + segRunFrame) a n := fun hr hA ↦ ⟨hA.1, hA.2.1, fun i hi ↦ (img ⟨_, hr, inRange_off0 hi⟩).1.1⟩
  have offT : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → (∀ r ∈ rs, 0 < r.2) → OffTable tb rs := fun hrs hpos r hr ↦
    ⟨apart_of_inRange (hpos r hr) (by decide) fun q h1 h2 ↦ (img ⟨r, hrs r hr, h1⟩).2.2.2 (.inl h2),
      fun g e b hb ↦ apart_of_inRange (hpos r hr) (hla.2.2 b (table_live ht e hb)).2.2.2.2.1 fun q h1 h2 ↦
        (img ⟨r, hrs r hr, h1⟩).2.2.2 (.inr ⟨g, e, b, hb, h2⟩)⟩
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunRoRegions ++ SegWalk.segPoolRegions) → RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 rs →
      RoPlaced (topoEnv W') c.S σ lv tb (c.virt d) rs := fun hrs hR r hr ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hR r hr
    have hs := hrs r hr
    have hi' : r ∈ segRunImageRegions := List.mem_append_right _ hs
    refine ⟨fun i hi ↦ (img ⟨r, hi', inRange_off0 hi⟩).1.2, h2, h3, fun i hi ↦ ?_⟩
    have hq : InRegions segRunImageRegions (r.1 + BitVec.ofNat 64 i) := ⟨r, hi', inRange_off0 hi⟩
    obtain ⟨-, -, -, -, -, k6, k7⟩ := h4 i hi
    rw [hE] at k6
    exact ⟨(img hq).2.1, (img hq).1.1, (img hq).2.2.1, (img hq).2.2.2, hW' _ ⟨r, List.mem_append_right _ hs, inRange_off0 hi⟩, k6, fun b hb hin ↦
      k7 b (Sofar.static_live so (hpre.imageStat _ hq) hb hin).1 hin⟩
  exact {
    df := hpre.df
    align := hpre.align
    shared := hsh
    planWF := hpre.planWF
    ins := hpre.ins
    readsGot := hpre.readsGot
    image := hI
    imageStat := fun q hq ↦ img hq
    readsStat := fun q hq ↦ (hpre.readsStat q hq).fresh so (.inr (.inl hq))
    disj := hpre.disj
    ro := fun r hr ↦
      have ⟨_, h2, h3, _⟩ := hpre.ro r hr
      ⟨fun i hi ↦ (img ⟨r, iRo hr, inRange_off0 hi⟩).1.2, h2, h3, fun i hi ↦ (img ⟨r, iRo hr, inRange_off0 hi⟩).1.1⟩
    consts := ⟨⟨fun l hl ↦ ⟨(hI.lookups l hl).1, (hI.lookups l hl).2, area (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))) (hpre.consts.1.1 l hl).2.2⟩,
        ⟨hI.frob, ⟨fun _ hi ↦ (img (errnoSlot_mem hi)).1.2,
          area (iCo (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) hpre.consts.1.2.1.2.1.2⟩, hpre.consts.1.2.1.2.2⟩,
        area (iCo (List.mem_append_right _ List.mem_cons_self)) hpre.consts.1.2.2⟩,
      hI.vtable, area (iCo (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) hpre.consts.2.2.1, hpre.consts.2.2.2⟩
    table := ⟨ht, hpre.table.2.1, fun g e b hb ↦ so.stackLive b (table_live ht e hb)⟩
    tabOff := fun q hq ⟨b, hb, hin⟩ ↦ by
      have hl := (hla.2.2 b (so.live_of_lv hb)).2.1
      exact not_inRange_both ((so.fresh b hb).2.2.1 b (List.mem_singleton_self b)).1 hl ht.2.1 hin hq
    errConsts := ⟨⟨hI.errBytes, fun r hr ↦ area (iEr hr) (hpre.errConsts.1.2 r hr)⟩, offT (fun _ ↦ iEr) errConstRegions_pos, fun q hq ↦
      have ⟨r, hr, hin⟩ := hq
      ⟨(img ⟨r, iEr hr, hin⟩).2.2.1, (hpre.errConsts.2.2 q hq).2⟩⟩
    roReads := hpre.roReads
    noPrint := hpre.noPrint
    planHead := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hpre.planHead q hq
      refine ⟨fun ho ↦ ?_, fun ⟨b, hb, hin⟩ ↦ so.lv_not_entry hb h1 h2 h3 hin, so.kept _ (fun h' ↦ h'.elim h1 h2) h3, h4⟩
      rcases so.own q ho with h' | h' | h'
      · exact h1 h'
      · exact isSome_isNone h3 h'
      · exact h2 h'
    runRo := ⟨fun t ht ↦ ⟨hI.runRo t ht, fun i hi ↦ (img ⟨_, iRu (List.mem_map_of_mem ht), inRange_off0 hi⟩).1.2, (hpre.runRo.1 t ht).2.2⟩,
      fun q ⟨r, hr, hin⟩ ↦ (img ⟨r, iRu hr, hin⟩).1.1, fun q hq ↦
        have ⟨r, hr, hin⟩ := hq
        ⟨(img ⟨r, iRu hr, hin⟩).2.2.1, (img ⟨r, iRu hr, hin⟩).2.2.2, hW' q ⟨r, List.mem_append_left _ hr, hin⟩⟩⟩
    segRo := ⟨hI.segRo, placed (fun _ hr ↦ List.mem_append_left _ hr) hpre.segRo.2⟩
    segPools := ⟨hI.segPools, placed (fun _ hr ↦ List.mem_append_right _ hr) hpre.segPools.2⟩
    hole := hpre.hole.of_kept so.hole }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryPre.fresh
