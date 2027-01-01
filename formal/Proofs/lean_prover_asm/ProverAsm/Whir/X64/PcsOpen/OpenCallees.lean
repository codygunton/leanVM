module

public import ProverAsm.Whir.X64.PcsOpen.OpenClaims
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `pcs::open`: all of the opening's precondition

`open_pre`: at the opening's call (`OpenStart`) all of `OpenPre` holds, for the arguments `openArgs`, on the stack that is left. So no fact of the opening's precondition is left to a caller of `pcs::open` but those of its own entry.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}
  {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)}

/-- **A read-only region is apart from each region of the opening's.** -/
theorem Ctx.ro_apart (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hlow : Low m0.dmem) (hS : 352 ≤ S) (hnew : ∀ r ∈ newRs a g ps, NewReg new r) {RS : List (BitVec 64 × Nat)} (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps)))
    {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) (hq : Apart t.1 t.2 a.queryArray.1 a.queryArray.2) : ∀ r ∈ RS, Apart t.1 t.2 r.1 r.2 := fun r hr => by
  have h := C.entry.pre
  have hr := hp.mem_iff.mp hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ht.apart_old hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [fixRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Still S σ0 a m0) ht.pos (show 0 < whirConfigBytes by decide) (fun i hi => ht.still h hi) fun i hi hst => hst.stack (conf_scr (entryOf h) hS (inRange_lt hi))
    · exact hq
  · exact C.still_apart hlow ht.pos (fun i hi => ht.still h hi) (hnew r hr)

omit [Kraken.Labels] in
theorem split_rs {xs ys : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRegions (xs ++ ys) q) : InRegions xs q ∨ InRegions ys q := by
  obtain ⟨r, hr, h⟩ := h
  exact (List.mem_append.mp hr).imp (fun hr => ⟨r, hr, h⟩) fun hr => ⟨r, hr, h⟩

theorem vt_word {vs : List (Label × Label)} (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hvs : ∀ v ∈ vs, (addrOf v.1, vtableCall + 8) ∈ openRo) (h : VtablesAt m0.dmem vs) : VtablesAt d.dmem vs := fun v hv =>
  ⟨(openRo_reg C.entry _ (hvs v hv)).word C le_rfl (h v hv).1, (h v hv).2⟩

theorem vt_ro (v : Label × Label) (hv : v ∈ openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) : (addrOf v.1, vtableCall + 8) ∈ openRo :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩))

/-- **What the opening and its callees need of the shared memory.** -/
theorem Ctx.callees (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hlow : Low m0.dmem) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) (hnew : ∀ r ∈ newRs a g ps, NewReg new r) {RS : List (BitVec 64 × Nat)}
    (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps))) : CalleesPre (S - 352) σ T pool wp tb cell openTables (RS ++ sc.regions T) d := by
  have h := C.entry.pre
  have hE := entryOf h
  have hq : QueryArrayPre σ0 T pool wp tb cell sc a m0.dmem := h.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨c1, c1'⟩, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h.2.2.2.2.1
  have sub : ∀ t ∈ openTables ++ calleeTables, t ∈ openTables ++ pcsOpenTables ++ calleeTables := fun t ht => by simp only [List.mem_append] at ht ⊢; tauto
  have reg : ∀ t ∈ tableRegions (openTables ++ calleeTables), RoReg S σ0 a m0 t := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact table_reg h _ (List.mem_map.mpr ⟨x, sub x hx, rfl⟩)
  have gr : (addrOf TranscriptTier.grindVtableLabel, 48) ∈ openRo := List.mem_append_right _ (List.mem_singleton_self _)
  have tl : (addrOf inTaskTlsIndexLabel, 16) ∈ openRo := by unfold openRo tlsIndexRegions; simp
  have gs : ∀ {q}, TranscriptTier.GrindShared pool wp T tb cell m0.dmem q → Still S σ0 a m0 q := fun {q} hg => by
    obtain ⟨n1, n2⟩ := c11 q hg
    refine ⟨?_, n2, fun h => n1 ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ old_mem)), h⟩, fun h => n1 ⟨_, List.mem_cons_self, h⟩⟩
    · rcases hg with hg | hg | hg
      · exact C.shared_mapped (.inl (hg.imp id fun hg => hg.imp id fun hg => hg.imp id .inl))
      · exact C.shared_mapped (.inl (.inr (.inr (.inr (.inr hg)))))
      · obtain ⟨i, hi, rfl⟩ := exists_off (b := (tb + addrOf inTaskDtpoffLabel, 1)) hg
        exact c10.1 i hi
  have rs0 : ∀ {q}, TranscriptTier.GrindShared pool wp T tb cell m0.dmem q → ¬ InRegions RS q := fun {q} hg => C.off_all hS hnew hp (gs hg) (fun ⟨r, hr, h⟩ => (c11 q hg).1 ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hr)), h⟩) fun h => (hq.2.2.2 q h).1 hg
  have rc : ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec, ProverAsm.Statement.Keccak.rcBytes.length) ∈ tableRegions (openTables ++ calleeTables) := List.mem_map.mpr ⟨(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes), List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)), rfl⟩
  refine ⟨⟨off_open hE hS hrsp c1, fun q hq' hin => ?_⟩, (reg _ rc).bytes C le_rfl c2, C.tables hS hrsp reg fun t ht => c3 t (sub t ht), fun r hr t ht => ?_, ?_, ⟨(openRo_reg C.entry _ gr).word C (show vtableCall + 8 ≤ 48 by decide) c6.1, c6.2⟩,
    vt_word C (fun v hv => ?_) c7, (openRo_reg C.entry _ tl).mapped_at C, (openRo_reg C.entry _ tl).word C (o := 8) (show 8 + 8 ≤ 16 by decide) c9, c10.of_agree fun i hi => C.same (gs (.inr (.inr (inRange_lt hi)))), fun q hg => ?_⟩
  · obtain ⟨r, hr, h1⟩ := hq'
    rw [List.mem_singleton.mp hr] at h1
    rcases split_rs hin with hin | hin
    · exact rs0 (.inr (.inl h1)) hin
    · obtain ⟨r, hr, h⟩ := hin
      exact c1' q ⟨_, List.mem_singleton_self _, h1⟩ ⟨r, List.mem_append_right _ hr, h⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact flip (C.ro_apart hlow hS hnew hp (reg _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) (flip (hq.2.2.1 t ht)) r hr)
    · exact c4 r (List.mem_append_right _ hr) t (sub t ht)
  · refine C.rodata (fun t ht i hi => ?_) fun t ht => c5 t ?_
    · rcases List.mem_append.mp ht with ht | ht
      · exact (reg t ht).still h hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact gs (.inr (.inl (inRange_lt hi)))
        · exact (reg _ rc).still h hi
        · exact (openRo_reg C.entry _ gr).still h hi
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, sub x hx, rfl⟩)
      · exact List.mem_append_right _ ht
  · have : v ∈ openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      rw [List.append_assoc, List.append_assoc] at hv
      exact List.mem_append_right _ hv
    exact vt_ro v this
  · have hg0 : TranscriptTier.GrindShared pool wp T tb cell m0.dmem q := hg.imp_left fun h => h.imp_left C.poolMem.mp
    refine ⟨fun hin => ?_, C.not_own (gs hg0)⟩
    obtain ⟨n1, -⟩ := c11 q hg0
    obtain ⟨r, hr, h1⟩ := hin
    rcases List.mem_cons.mp hr with rfl | hr
    · exact n1 ⟨_, List.mem_cons_self, scratch_open hE hS hrsp h1⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact n1 ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, sub x hx, rfl⟩)), h1⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact rs0 hg0 ⟨r, hr, h1⟩
    · exact n1 ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hr)), h1⟩

end
end
end ProverAsm.Whir.X64.PcsOpen
