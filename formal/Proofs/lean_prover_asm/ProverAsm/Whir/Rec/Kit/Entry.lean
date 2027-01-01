module

public import ProverAsm.Contract.Whir.RecImage
public import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Whir.Rec.Kit.Ps
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The recursive prover's entry, for the kit

From `RecEntry` and `RecImage`: `home_of` (what each step of the body needs of the entry), `args_of` (the stack argument) and `ro_of` (the read-only data).
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir
open LeanVM.Parameters

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {q : BitVec 64}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

omit [Kraken.Labels] in
theorem inRegions_append {l l' : List (BitVec 64 × Nat)} : InRegions (l ++ l') q ↔ InRegions l q ∨ InRegions l' q :=
  ⟨fun ⟨r, hr, h⟩ ↦ (List.mem_append.mp hr).imp (fun hr ↦ ⟨r, hr, h⟩) fun hr ↦ ⟨r, hr, h⟩,
    fun h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_left _ hr, h⟩) fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_right _ hr, h⟩⟩

omit [Kraken.Labels] in
theorem ps_region : (a.ps, 288) ∈ a.regions := by simp [RecArgs.regions]

omit [Kraken.Labels] in
/-- The `ProverState` and the taken blocks are among the call's regions. -/
theorem region_of {r : BitVec 64 × Nat} (h : r ∈ (a.ps, 288) :: taken) : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
  rw [List.append_assoc]
  exact (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_append_left _ ps_region) (List.mem_append_right _)

/-- The `ProverState` is data memory at the entry. -/
theorem ps_mapped (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : Mapped m0.dmem a.ps 288 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hps, -, -, hl, hreg, -, -⟩ := hE.pre
  have hpw : ((a.ps, 288) :: a.psBufs.blocks).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine hreg.2.sublist ?_
    rw [show (a.ps, 288) :: a.psBufs.blocks = [(a.ps, 288)] ++ a.psBufs.blocks from rfl, List.append_assoc]
    exact (List.singleton_sublist.mpr ps_region).append (List.sublist_append_right _ _)
  exact ProverAsm.Transcript.X64Tier.ProverStateAt.mapped (toHeap hps hrt.2.2.1 hl
    ⟨fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ (hreg.1 _ (region_of List.mem_cons_self)).1.1) fun hr ↦ (hrt.2.2.1.2.2 r (hl r hr)).2.1, hpw⟩) _ List.mem_cons_self

/-- **The entry**, for each step of the body. -/
theorem home_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) : Home rt S σ T pool wp tb cell sc taken a.ps m0 := by
  have hm := ps_mapped hE
  obtain ⟨hrt, hready, h16, -, ⟨-, -, -, -, -, -, -, -, -, ht0, hsh⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, hlp, hreg, hscr, ⟨-, hw1, hw2, hshared, hro, hstart⟩⟩ := hE.pre
  have hbl : ∀ b ∈ (a.ps, 288) :: taken, b ∈ a.regions ++ a.owned ++ a.psBufs.blocks := fun b hb ↦ region_of hb
  have hcr : ∀ q, ¬ InRegions (sc.regions T ++ (a.regions ++ a.owned ++ a.psBufs.blocks)) q → ¬ InRegions (sc.regions T ++ (a.ps, 288) :: taken) q := fun q h ⟨r, hr, hin⟩ ↦
    h ⟨r, (List.mem_append.mp hr).elim (List.mem_append_left _) fun hr ↦ List.mem_append_right _ (hbl r hr), hin⟩
  have htask := hsh (inTaskAt tb) (.inr (.inr (by simp [InRange])))
  exact {
    rt := hrt
    align := h16
    ready := hready
    live := fun b hb ↦ (List.mem_append.mp hb).elim (hlo b) (hlp b)
    psMap := hm
    regs := fun r hr ↦ hreg.1 r (hbl r hr)
    apart := fun b hb ↦ by
      have hl := hreg.2
      rw [List.append_assoc] at hl
      exact (List.pairwise_append.mp hl).2.2 _ ps_region b hb
    scr := fun q hq ⟨r, hr, hin⟩ ↦ hscr q hq ⟨r, List.mem_append_left _ (hbl r hr), hin⟩
    scrStack := fun q ⟨r, hr, hin⟩ ↦ Fragment.not_scratchRet_of_offStack hrt.1 (hE.jobs.2.2.2.1 r hr) hin
    shared := fun q hq ↦ ⟨(hshared q hq).1, (hshared q hq).2.1, hcr q (hshared q hq).2.2.2⟩
    got := fun q hq ↦ (hshared q hq).2.2.1
    wraps := ⟨hw1, hw2⟩
    threadRo := fun hT q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hq
      exact ⟨h1, h2, h3, hcr q fun h ↦ (inRegions_append.mp h).elim h4 fun ⟨r, hr, hin⟩ ↦ List.not_mem_nil (h5 r hr hin)⟩
    start := hstart
    task0 := ht0
    taskMap := by simpa using ht0.1 0 (by decide)
    taskOwn := htask.2
    taskOff := ⟨fun h ↦ htask.1 ⟨_, List.mem_cons_self, h⟩, fun ⟨r, hr, hin⟩ ↦ htask.1 ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_right _ (List.mem_append_right _ hr)
      · exact List.mem_append_right _ (List.mem_append_left _ (hbl r hr)), hin⟩⟩
    taskPool := ⟨fun h ↦ hI.inTaskOff (.inl (.inl h)), fun hT ↦ htb ▸ (hready.2.2.2.1 hT).1⟩ }

/-- **The stack argument**, above the return address. -/
theorem args_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : Args σ T pool wp tb cell sc taken a.ps m0 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, -, -, -, -, -⟩ := hE.pre
  obtain ⟨hw, ha⟩ := hI.arg
  have hin : ∀ {i}, i < 8 → InRange (off (rspOf m0) 8) 8 (off (off (rspOf m0) 8) i) := fun hi ↦ inRange_lt' hi
  refine ⟨hw, hm, fun i hi ↦ ?_, fun i hi ↦ (ha _ (hin hi)).2.2.2⟩
  · obtain ⟨h2, h3, h4, -⟩ := ha _ (hin hi)
    refine ⟨?_, ?_, fun ⟨r, hr, hq⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hq⟩⟩
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact h2 h
      · exact not_none_of_some (hm i hi) h
      · obtain ⟨r, hr, hq⟩ := line_region hj h
        exact h4 ⟨r, List.mem_append_left _ hr, hq⟩
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact h3 (.inl h)
      · exact h3 (.inr h)
      · obtain ⟨r, hr, hq⟩ := cell_region hj h
        exact h4 ⟨r, List.mem_append_left _ hr, hq⟩

/-- **The read-only data**: nothing that the call runs writes it. -/
theorem ro_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : RoAt S σ T pool wp tb cell sc taken a.ps m0 readOnly := by
  obtain ⟨hrt, -, -, -, ⟨-, -, htab, hap, -, -, -, -, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -⟩ := hE.pre
  have hoff : ∀ r ∈ readOnly, ∀ b ∈ (a.ps, 288) :: taken, ∀ q, InRange r.1 r.2 q → ¬ InRange b.1 b.2 q := fun r hr b hb q hq hq' ↦ by
    have hb' := region_of hb
    have hw := (hreg.1 b hb').1.1
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact not_both_of_apart (hap b (List.mem_append_left _ hb') t ht) hw (htab t ht).2.2.1 hq' hq
      · exact not_both_of_apart (hE.jobs.1.2.2 r hr b hb') (hE.jobs.1.2.1 r hr).1.1 hw hq hq'
    · exact hI.vtable q ⟨r, hr, hq⟩ ⟨b, hb, hq'⟩
  refine ⟨fun r hr i hi ↦ (hI.ro.1 r hr).some _ (inRange_lt' hi), fun r hr ↦ ⟨(hI.ro.1 r hr).offStack hrt.1, (hI.ro.1 r hr).got⟩, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  have h := hI.ro.1 r hr
  refine ⟨h.own q hq, fun hx ↦ (inRegions_append.mp hx).elim (h.scratch q hq) fun ⟨b, hb, hq'⟩ ↦ hoff r hr b hb q hq hq', h.shared q hq, fun e ↦ hI.ro.2 r hr (e ▸ hq)⟩

omit [Kraken.Labels] in
/-- `first_nonce`'s tables are among the callees'. -/
theorem firstNonce_sub {t : Label × List UInt8} (ht : t ∈ Keccak.firstNonceTables) : t ∈ recTables ++ calleeTables :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ht))

end

end ProverAsm.Whir.Rec.Kit
