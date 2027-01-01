module

public import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Commit.X64.Ood.Inv
import ProverAsm.Heavy

/-!
# The transcript's calls inside the recursive prover

- `psCallPre`: a call on the `ProverState` at a cut meets `PsCallPre`, for any other regions `extra` that it reads or writes.
- `grindPre`: a call of `grind` meets `GrindPre`.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Whir
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier hiding InRegions
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-- A byte of a part of a region. -/
theorem inRange_off {b q : BitVec 64} {o k n : Nat} (h : InRange (b + BitVec.ofNat 64 o) k q) (ho : o + k ≤ n) : InRange b n q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by omega)

variable [Kraken.Labels] {rt : Runtime} {S n Sg : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {m0 m : MachineData} {q : BitVec 64}
  {f : Nat} {lines : Nat → BitVec 64 × Nat} {own blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}

local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0

/-- **A call on the `ProverState` at a cut**: each region of `extra` does not wrap around, is none of the runtime's, and shares no byte with the callee's stack, the `ProverState` and its blocks. -/
theorem psCallPre {extra : List (BitVec 64 × Nat)} (H : Home') (hk : Kept' f blocks ps m0 σ' lines own m) (hS : 48 ≤ f) (hn : n + f ≤ S) (h16 : f % 16 = 0)
    (hps : ProverStateAt σ' m.dmem ps sp proof openings h) (hbl : ∀ b ∈ h.blocks, b ∈ own) (hex : extra.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpos : ∀ r ∈ extra, 0 < r.2 ∧ NoWrap r.1 r.2)
    (hoff : ∀ r ∈ extra, ∀ q, InRange r.1 r.2 q → ¬ scratchRet m n q ∧ ¬ InRange ps 288 q ∧ ¬ σ'.own q ∧ ¬ InRegions h.blocks q) : PsCallPre rt n σ' ps sp proof openings h extra m := by
  have hrt : RtPre rt n σ' m := hk.rtPre H (by omega) hn
  have hpr := H.regs _ List.mem_cons_self
  have hsub : ∀ {q}, scratchRet m n q → scratchRet m0 S q := fun hq ↦ stk_ret H (hk.callee_ret H (by omega) hn hq)
  have hsw : NoWrap (stackRegion m n).1 (stackRegion m n).2 := by
    have h1 := H.rsp
    have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [hk.rsp, H.sub (by omega)]
    unfold stackRegion NoWrap
    simp only
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega
  have hbw := hps.2.2.2.2.2.2.1
  have hbp : ∀ b ∈ h.blocks, 0 < b.2 := fun b hb ↦ (hk.la.2.2 b (hk.own.live b (hbl b hb))).2.2.2.2.1
  have hps1 : ∀ {q}, InRange ps 288 q → ¬ σ'.own q := fun {q} hq ho ↦ (hk.mine H (by omega) (.inr (.inl hq))).2.1 (.inl ho)
  have hrule := hk.rule H h16 (by omega)
  refine ⟨hk.df, hrule.1, hrt, hps, ⟨fun r hr ↦ ?_, ?_⟩, ?_, hpr.2.2⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (List.mem_cons.mp hr).elim (fun e ↦ e ▸ hsw) fun hr ↦ (hpos r hr).2
    · exact hbw r hr
  · refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hex⟩, hps.2.2.2.2.2.2.2, fun r hr b hb ↦ ?_⟩
    · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (hpos r hr).1 hsw (hpos r hr).2 fun q h1 h2 ↦ (hoff r hr q h2).1 h1
    · have hb0 : 0 < b.2 := (List.mem_cons.mp hb).elim (fun e ↦ e ▸ (by decide : 0 < 288)) (hbp b)
      rcases List.mem_cons.mp hr with rfl | hr
      · refine Fragment.apart_of_disjoint (Nat.succ_pos _) hb0 hsw (hbw b hb) fun q h1 h2 ↦ ?_
        rcases List.mem_cons.mp hb with rfl | hb
        · exact H.stk_blocks (hsub h1) ⟨_, List.mem_cons_self, h2⟩
        · exact hk.own_stk H (hbl b hb) h2 (hsub h1)
      · refine Fragment.apart_of_disjoint (hpos r hr).1 hb0 (hpos r hr).2 (hbw b hb) fun q h1 h2 ↦ ?_
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hoff r hr q h1).2.1 h2
        · exact (hoff r hr q h1).2.2.2 ⟨b, hb, h2⟩
  · rintro q ⟨r, hr, hin⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hps1 hin
    · exact (hoff r hr q hin).2.2.1

variable {a : RecArgs} {W : Array E}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **A call of `grind` at a cut meets its precondition.** -/
theorem grindPre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : Kept' f taken a.ps m0 σ' lines own m)
    (hS : 48 ≤ f) (hn : grindStack Sg + f ≤ S) (h16 : f % 16 = 0) (hps : ProverStateAt σ' m.dmem a.ps sp proof openings h) (hbl : ∀ b ∈ h.blocks, b ∈ own) (hg : sp.ground = none)
    (hrdi : reg m .rdi = a.ps) : GrindPre rt Sg tb cell σ' T pool wp { sc with lines := lines } sp proof openings h m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  obtain ⟨-, -, -, -, ⟨⟨⟨hpn, -⟩, -⟩, hrc, htab, -, -, hvt, -, -, hto, -, -⟩, -⟩ := hE.pre
  have hready := hk.ready
  have hsub : ∀ {q}, scratchRet m (grindStack Sg) q → scratchRet m0 S q := fun hq ↦ stk_ret H (hk.callee_ret H (by omega) hn hq)
  -- the read-only data: `first_nonce`'s tables, the vtable, the `tls_index`
  have tro : ∀ {q}, InRegions (tableRegions firstNonceTables) q → InRegions readOnly q := fun {q} ⟨r, hr, hin⟩ ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, firstNonce_sub ht, rfl⟩)), hin⟩
  have hvr : (addrOf grindVtableLabel, 48) ∈ readOnly := List.mem_append_right _ (List.mem_singleton_self _)
  have hxr : (addrOf inTaskTlsIndexLabel, 16) ∈ readOnly := List.mem_append_left _ (List.mem_append_right _ (by simp [recRo, tlsIndexRegions]))
  have hxw : NoWrap (addrOf inTaskTlsIndexLabel) 16 := (R.off _ hxr).1.1
  have hro : ∀ {q}, GrindRo q → InRegions readOnly q := fun hq ↦ hq.elim (fun h ↦ ⟨_, hvr, h⟩) fun h ↦ ⟨_, hxr, h⟩
  have word : ∀ {b : BitVec 64} {n v : Nat}, ProverAsm.Runtime.WordAt m0.dmem b n v → (∀ q, InRange b n q → InRegions readOnly q) → ProverAsm.Runtime.WordAt m.dmem b n v :=
    fun hv hin ↦ hv.of_agree fun i hi ↦ (R.now H hk (hin _ (inRange_lt' hi))).1
  -- what is off the stack, the structure and the held blocks at the entry, and not in a scratch now, is off what the call may write
  have hoff : ∀ {q}, ¬ scratchRet m0 S q → ¬ InRange a.ps 288 q → ¬ InRegions own q → ¬ InRegions (({ sc with lines := lines } : Scratches).regions T) q →
      ¬ InRegions (stackRegion m (grindStack Sg) :: (a.ps, psSize) :: h.blocks ++ ({ sc with lines := lines } : Scratches).regions T) q := fun {q} h1 h2 h3 h4 ⟨r, hr, hin⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact h1 (hsub hin)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact h2 hin
        · exact h3 ⟨r, hbl r hr, hin⟩
    · exact h4 ⟨r, hr, hin⟩
  have hRoff : ∀ {q}, InRegions readOnly q → ¬ InRange a.ps 288 q ∧ ¬ InRegions own q := fun {q} hq ↦ by
    obtain ⟨h1, h2, -, -⟩ := R.free q hq
    have hb : ¬ InRegions ((a.ps, 288) :: taken) q := fun h ↦ h2 (inRegions_append.mpr (.inr h))
    refine ⟨fun h ↦ hb ⟨_, List.mem_cons_self, h⟩, fun ⟨b, hb', hin⟩ ↦ (hk.own_src hb' hin).elim ?_ fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩⟩
    rintro (h | h | ⟨i, hi, hl⟩)
    · exact h1 h
    · obtain ⟨r, hr, hin⟩ := hq
      exact not_none_of_some (mapped_in (R.map r hr) hin) h
    · exact h2 (inRegions_append.mpr (.inl (line_region hi hl)))
  -- the shared words
  have hshare : ∀ {q}, GrindShared pool wp T tb cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q →
      (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q) ∨ q = inTaskAt tb := fun {q} hq ↦ by
    rcases hq with ((hq | hq | hq | hq) | hq | hq) | hq
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr hq)))))
    · refine .inr (sub_eq_zero.mp (BitVec.eq_of_toNat_eq ?_))
      have hx : (q - inTaskAt tb).toNat < 1 := hq
      show (q - inTaskAt tb).toNat = 0
      omega
    · exact .inl (.inr hq)
  have hSoff : ∀ {q}, (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q) ∨ q = inTaskAt tb → ¬ scratchRet m0 S q ∧ ¬ InRange a.ps 288 q ∧ ¬ InRegions own q ∧
      ¬ InRegions (({ sc with lines := lines } : Scratches).regions T) q ∧ ¬ σ'.own q ∧ ¬ InRegions readOnly q := fun {q} hq ↦ by
    have hro' : ¬ InRegions readOnly q := fun hr ↦ hq.elim (R.now H hk hr).2.2.2.2.1 (R.free q hr).2.2.2
    have key : ¬ scratchRet m0 S q ∧ ¬ RtMem σ T sc.lines m0.dmem q ∧ ¬ InRegions (sc.regions T ++ (a.ps, 288) :: taken) q := by
      rcases hq with hq | rfl
      · have hb := hk.shared_back hq
        exact ⟨(H.shared q hb).1, (H.poolByte (hb.elim .inl fun h ↦ .inr (.inl h))).2.1, (H.shared q hb).2.2⟩
      · exact ⟨H.taskOff.1, H.task_rt, H.taskOff.2⟩
    obtain ⟨k1, k2, k3⟩ := key
    have hb : ¬ InRegions ((a.ps, 288) :: taken) q := fun h ↦ k3 (inRegions_append.mpr (.inr h))
    have hrt : ¬ RtMem σ' T lines m.dmem q := fun hx ↦ (hk.back hx).elim k2 fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    refine ⟨k1, fun h ↦ hb ⟨_, List.mem_cons_self, h⟩, fun ⟨b, hb', hin⟩ ↦ (hk.own_src hb' hin).elim k2 fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩, fun hx ↦ ?_,
      fun hx ↦ hrt (.inl hx), hro'⟩
    rcases scr_now (σ' := σ') (m := m) hx with ⟨i, hi, hc⟩ | hx
    · exact k3 (inRegions_append.mpr (.inl (cell_region hi hc)))
    · exact hrt hx
  have hcall : PsCallPre rt (grindStack Sg) σ' a.ps sp proof openings h (tableRegions firstNonceTables) m := by
    refine psCallPre H hk hS hn h16 hps hbl hI.tables (fun r hr ↦ ?_) fun r hr q hq ↦ ?_
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact ⟨(show ∀ t ∈ firstNonceTables, 0 < t.2.length by decide +kernel) t ht, (htab t (firstNonce_sub ht)).2.2.1⟩
    · have hr' := tro ⟨r, hr, hq⟩
      have hw := R.now H hk hr'
      exact ⟨fun h ↦ hw.2.2.2.2.2 (hsub h), (hRoff hr').1, hw.2.2.1, fun ⟨b, hb, hin⟩ ↦ (hRoff hr').2 ⟨b, hbl b hb, hin⟩⟩
  have hrt : RtPre rt (grindStack Sg) σ' m := hk.rtPre H (by omega) hn
  unfold GrindPre
  dsimp only
  rw [hrdi]
  refine ⟨hcall, fun i hi ↦ ?_, (R.sub (ts' := tableRegions firstNonceTables) fun r hr ↦ ?_).tablesAt H hk (by omega) hn fun t ht ↦ htab t (firstNonce_sub ht),
    fun t ht ↦ hI.got _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, firstNonce_sub ht, rfl⟩)), hg, ⟨0, hready.1.2.2.2.2.2.2.2.2, by decide⟩, hready, fun hT ↦ ?_, H.wraps.1, H.wraps.2, hpn,
    ?_, ⟨word hvt.1 fun q hq ↦ hro (.inl (inRange_off hq (by decide))), hvt.2⟩, fun i hi ↦ (R.now H hk (hro (.inr (inRange_lt' hi)))).2.1, hxw,
    word hto fun q hq ↦ hro (.inr (inRange_off (o := 8) hq (by decide))), hk.inTask, fun hq ↦ ?_, hI.inTaskGot, fun q ⟨r, hr, h1⟩ h2 ↦ ?_,
    (R.sub (ts' := [(addrOf grindVtableLabel, 48)]) fun r hr ↦ List.mem_singleton.mp hr ▸ hvr).rodataSafe H hk, fun q hq ↦ ?_, fun q hq ↦ ?_, hk.startReady H, fun hT q hq ↦ ?_,
    fun hT q hq hr ↦ ?_⟩
  · have hi' : i < rcSize := by rwa [Transcript.X64Tier.Grind.rcBytes_length] at hi
    exact (R.now H hk (tro ⟨_, Transcript.X64Tier.Grind.rc_tables, inRange_lt' hi'⟩)).1.trans (hrc i hi)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, firstNonce_sub ht, rfl⟩))
  · have := hready.1.2.1 hT
    rwa [htb] at this
  · rintro q hq ⟨r, hr, hin⟩
    have hmine : ∀ {q}, Mine S a.ps own m0 q → ¬ InRegions (({ sc with lines := lines } : Scratches).regions T) q := fun hm hx ↦ by
      obtain ⟨h1, h2, -⟩ := hk.mine H (by omega) hm
      exact (scr_now (σ' := σ') (m := m) hx).elim (fun hc ↦ h1 (.inr (.inr hc))) h2
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · rcases scr_now (σ' := σ') (m := m) hq with ⟨i, hi, hc⟩ | hx
        · exact H.scrStack _ (cell_region hi hc) (hsub hin)
        · exact hk.stk_rt H (hsub hin) hx
      · exact (R.now H hk (tro ⟨r, hr, hin⟩)).2.2.2.1 hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hmine (.inr (.inl hin)) hq
      · exact hmine (.inr (.inr ⟨r, hbl r hr, hin⟩)) hq
  · obtain ⟨freed, -, hD, -⟩ := id hk.run
    rcases ProverAsm.Commit.X64.Ood.poolReads_back hD hq with hq | ⟨hT, hq⟩
    · exact hI.inTaskOff hq
    · exact H.taskPool.2 hT hq
  · obtain rfl := List.mem_singleton.mp hr
    exact (hSoff (hshare (.inl (.inr (.inr h1))))).2.2.2.2.2 (inRegions_append.mpr (.inr h2))
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hSoff (hshare hq)
    have h7 := hoff h1 h2 h3 h4
    refine ⟨fun ⟨r, hr, hin⟩ ↦ ?_, h5⟩
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with ((rfl | hr) | rfl | hr) | hr
    · exact h7 ⟨_, by simp, hin⟩
    · exact h6 (tro ⟨r, hr, hin⟩)
    · exact h7 ⟨(a.ps, psSize), by simp, hin⟩
    · exact h7 ⟨r, by simp [hr], hin⟩
    · exact h7 ⟨r, by simp [hr], hin⟩
  · have hq' := hro hq
    have hw := R.now H hk hq'
    exact ⟨hoff hw.2.2.2.2.2 (hRoff hq').1 (hRoff hq').2 hw.2.2.2.1, hw.2.2.1⟩
  · obtain ⟨h1, h2, h3, h4⟩ := H.threadRo hT q hq
    have hm := (H.start hT).1 q (.inr hq)
    have hb : ¬ InRegions ((a.ps, 288) :: taken) q := fun h ↦ h4 (inRegions_append.mpr (.inr h))
    have k2 : ¬ RtMem σ T sc.lines m0.dmem q := by
      rintro (h | h | ⟨i, hi, hl⟩)
      · exact h2 h
      · exact not_none_of_some hm h
      · exact h4 (inRegions_append.mpr (.inl (line_region hi hl)))
    have hrt : ¬ RtMem σ' T lines m.dmem q := fun hx ↦ (hk.back hx).elim k2 fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    refine ⟨hoff h1 (fun h ↦ hb ⟨_, List.mem_cons_self, h⟩) (fun ⟨b, hb', hin⟩ ↦ (hk.own_src hb' hin).elim k2 fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩) fun hx ↦ ?_,
      fun hx ↦ hrt (.inl hx), h3⟩
    rcases scr_now (σ' := σ') (m := m) hx with ⟨i, hi, hc⟩ | hx
    · exact h4 (inRegions_append.mpr (.inl (cell_region hi hc)))
    · exact hrt hx
  · have hw : WorkerMem σ' wp T sc.tbs m.dmem q := hq.elim (fun h ↦ .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ ↦ .inl ⟨i, hi, .inr h⟩
    refine (hSoff (.inl (.inr hw))).2.2.2.2.2 ((inRegions_append.mp hr).elim (fun h ↦ inRegions_append.mpr (.inr h)) fun ⟨r, hr, hin⟩ ↦ ⟨_, hxr, List.mem_singleton.mp hr ▸ hin⟩)

end

end ProverAsm.Whir.Rec.Kit
