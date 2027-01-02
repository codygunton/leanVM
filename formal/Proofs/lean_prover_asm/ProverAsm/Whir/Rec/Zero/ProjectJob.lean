module

public import ProverAsm.Whir.Rec.Zero.States
public import ProverAsm.Whir.Rec.Zero.Site54
public import ProverAsm.Whir.Open.Calls.DispBlocks
public import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Model.Whir.StackOpen.ProjectFinish
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# The projection's job on the pool's threads (x86-64)

- `rows_join`: the claims' rows and their blocks, over a tiling, are the rows and the blocks of all tasks.
- `project_body`: from `ProjectClaims` and the job's memory (`JobIn`), the job is one of the body's (`BlocksBody`).
- `project_pool`: **the dispatch** (272 to 406): each task's row is in its place, its block held; or a claim's allocation was refused.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Whir.Open (FrLow itAt Lead SiteRo BlocksBody DispatchedTo disp_blocks)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks of the tasks `s` to `s + n - 1`. -/
def taskBlocks (y : Lay) (pn : Nat → BitVec 64) (s n : Nat) : List (BitVec 64 × Nat) := (List.range' s n).map fun t ↦ (pn t, 24 * y.nT)

/-- The trampoline of the job. -/
def projectLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192ENCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB2B_5Terms7project0E0E0B2F_"

/-- The job as the pool has it. -/
def projectJob [Host] (y : Lay) : Job := ⟨y.e, addrOf projectVtableLabel, y.n, Kraken.label! projectLabel⟩

end

public section

theorem row_size (T : Tms) (stack : Array K) (per nR t : Nat) : (partRow T stack per nR t).size = T.nTerms := by
  unfold partRow
  rw [(ProverAsm.Model.Whir.StackOpen.finish_row _ _ _).1, Array.size_replicate]

theorem blocks_perm (y : Lay) (pn : Nat → BitVec 64) (s : Nat) : ∀ n, (y.blocks pn s n).Perm (taskBlocks y pn s n)
  | 0 => .refl _
  | n + 1 => by
    unfold taskBlocks
    rw [List.range'_1_concat, List.map_append]
    exact ((blocks_perm y pn s n).cons _).trans (List.perm_append_singleton _ _).symm

section
variable [Host]

theorem rowAt_keep {d d' : DataMem} {a p : BitVec 64} {r : Array E} (h : RowAt d a p r) (ha : ∀ q, InRange a 24 q → d'.get? q = d.get? q) (hp : ∀ q, InRange p (24 * r.size) q → d'.get? q = d.get? q) : RowAt d' a p r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have w : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun {o v} ho h ↦ ProverAsm.Runtime.LocalJob.wordAt_congr h fun i hi ↦ ha _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega))
  exact ⟨w (by decide) h1, w (by decide) h2, w (by decide) h3, fun i hi ↦ (hp _ (inRange_lt' hi)).trans (h4 i hi)⟩

/-- **The rows of all tasks**, from those of the claims. -/
theorem rows_join {y : Lay} {T n : Nat} {d : DataMem} {gs : Claim → List (BitVec 64 × Nat)} : ∀ {cs : List Claim} {c0 : Nat}, Tiles T c0 n cs → (∀ c ∈ cs, rowsQ y c (gs c) d) →
    ∃ pn, (cs.flatMap gs).Perm (taskBlocks y pn c0 (n - c0)) ∧ ∀ t, c0 ≤ t → t < n → RowAt d (y.outA t) (pn t) (y.row t)
  | [], c0, ht, _ => by
    have ht : n ≤ c0 := ht
    refine ⟨fun _ ↦ 0, ?_, fun t h1 h2 ↦ by omega⟩
    rw [show n - c0 = 0 by omega]
    exact .refl _
  | k :: ks, c0, ht, h => by
    obtain ⟨rfl, k2, k3, -, k5⟩ := ht
    obtain ⟨pk, hb, hr, -⟩ := h k List.mem_cons_self
    obtain ⟨pn, hp, hr'⟩ := rows_join k5 fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    refine ⟨fun t ↦ if t < k.stop then pk t else pn t, ?_, fun t h1 h2 ↦ ?_⟩
    · have e : List.range' k.start (n - k.start) = List.range' k.start (k.stop - k.start) ++ List.range' k.stop (n - k.stop) := by
        have := List.range'_append_1 (s := k.start) (m := k.stop - k.start) (n := n - k.stop)
        rw [show k.start + (k.stop - k.start) = k.stop by omega, show k.stop - k.start + (n - k.stop) = n - k.start by omega] at this
        exact this.symm
      unfold taskBlocks
      rw [e, List.map_append, List.flatMap_cons, hb]
      refine List.Perm.append ((blocks_perm y pk _ _).trans (.of_eq ?_)) (hp.trans (.of_eq ?_))
      · exact List.map_congr_left fun t ht ↦ by
          have := List.mem_range'_1.mp ht
          simp only
          rw [ite_eq_left (by omega)]
      · exact List.map_congr_left fun t ht ↦ by
          have := List.mem_range'_1.mp ht
          simp only
          rw [ite_eq_right (by omega)]
    · simp only
      split
      · have := hr (t - k.start) (by omega)
        rwa [show k.start + (t - k.start) = t by omega] at this
      · exact hr' t (by omega) h2

end

theorem jobIn_because {kt : Nat} {y : Lay} {rt : Runtime} {S : Nat} {job : Job} {J : BitVec 64 → Prop} {e : DataMem} [Host] (h : JobIn kt y rt S job J e) (short : Prop) : @JobIn (Host.because short) kt y rt S job J e := by
  because_of h at short

theorem proj_exits [Host] (kp : Nat) : AllocExits (projCalls kp) := fun s hs st h _ ↦ by
  unfold projCalls at hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact FailStop.alloc h

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {k kt kp kf kd ka : Nat} {st : MachineState} {y : Lay} {J : BitVec 64 → Prop}

/-- **The job is one of the body's.** -/
theorem project_body (hc : ∀ [Host], ProjectClaims) (ht : Placed ProverX64V3Clmul.Whir.BasisTermsClosure0.code kt) (hpc : Placed ProverX64V3Clmul.Whir.ProjectClosure0.code kp) (hf : Placed ProverX64V3Clmul.Whir.BasisFlush.code kf)
    (hd : Placed ProverX64V3Clmul.Whir.BasisProjectionProjection.code kd) (ha : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) {s : MachineData}
    (hin : JobIn kt y rt Sd (projectJob y) J s.dmem) (he : y.e = fr m0 1504) (hn : y.n = (reg s .r13).toNat) (hn62 : y.n < 2 ^ 58)
    (bytes : ∀ q, J q → (FrLow m0 recFrame q ∧ ¬ FrW site54 (rspOf m0 - BitVec.ofNat 64 recFrame) q) ∨ InRegions own q ∨ InRegions ts q) (out : ∀ q, InRange y.buf (24 * y.n) q → InRegions own q) :
    BlocksBody site54 rt T sc.tbs cell m0 recFrame Sd own ts (projectJob y) J (fun _ ↦ y.Rd) (outW y) (rowsQ y) ends (ClaimNull (projCalls kp)) (InRange y.buf (24 * y.n)) s := by
  have hnw := hin.outNw
  unfold NoWrap at hnw
  have hon : ∀ t < y.n, (y.outA t).toNat = y.buf.toNat + 24 * t := fun t ht ↦ toNat_add_ofNat _ _ (by omega)
  have hot : ∀ t < y.n, ∀ q, InRange (y.outA t) 24 q ↔ y.buf.toNat + 24 * t ≤ q.toNat ∧ q.toNat < y.buf.toNat + 24 * t + 24 := fun t ht q ↦ by
    rw [inRange_iff (by rw [hon t ht]; omega), hon t ht]
  refine
    { data := he
      vtable := rfl
      tasks := hn
      small := Nat.lt_trans hn62 (by decide)
      bytes := bytes
      reads := fun c q _ hq ↦ (hin.read q hq).1
      writes := fun c q hc ⟨t, h1, h2, h3⟩ ↦ ?_
      wr := out
      run := ⟨_, (CauseStops.null (calls := fun h ↦ @projCalls h kp) (fun h ↦ @proj_exits h kp) fun short hs ↦
          .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) .nil)))))).mono (fun _ h ↦ h),
        fun short ↦ @hc (Host.because short) kt kp kf kd ka ht hpc hf hd ha _ (fun _ h ↦ h) y rt Sd T sc.tbs (projectJob y) cell J s.dmem (jobIn_because hin short)⟩
      apart := fun c c' hc hc' hr q ⟨t, h1, h2, h3⟩ hq ↦ ?_
      frame := fun c bs d d' hc ⟨pn, hb, hr, hz⟩ hq ↦ ⟨pn, hb, fun u hu ↦ rowAt_keep (hr u hu) (fun q hx ↦ ?_) (fun q hx ↦ ?_), hz⟩ }
  · have ht : t < y.n := Nat.lt_of_lt_of_le h2 hc.2.1
    refine ⟨(hin.out t ht q h3).1, ?_⟩
    have := (hot t ht q).mp h3
    rw [inRange_iff hnw]
    omega
  · have ht : t < y.n := Nat.lt_of_lt_of_le h2 hc.2.1
    rcases hq with ⟨t', h1', h2', h3'⟩ | hq
    · have ht' : t' < y.n := Nat.lt_of_lt_of_le h2' hc'.2.1
      have a1 := (hot t ht q).mp h3
      have a2 := (hot t' ht' q).mp h3'
      unfold RangesApart at hr
      omega
    · exact (hin.read q hq).2 t ht h3
  · exact hq q (.inr (.inl ⟨c.start + u, by omega, by omega, hx⟩))
  · refine hq q (.inr (.inr ⟨(pn (c.start + u), 24 * y.nT), ?_, ?_⟩))
    · rw [hb]
      exact (blocks_perm y pn _ _).mem_iff.mpr (List.mem_map.mpr ⟨c.start + u, List.mem_range'_1.mpr (by omega), rfl⟩)
    · rwa [show (y.row (c.start + u)).size = y.nT from row_size _ _ _ _ _] at hx

/-- **The projection on the pool's threads**, from the test of `POOL` (272) to the site's end (406), or to a claim's refused allocation. -/
theorem project_pool (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hp : Placed recCode k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 site54.vt (Kraken.label! projectLabel)) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 recFrame tb m1 st.data)
    (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hT : 2 ≤ T) (hbud : rt.budget ≤ Sd + drainFrame) (hdr : DrainSpecMachine rt Sd cell sc.off) (hhole : HoleOff rt)
    (B : BlocksBody site54 rt T sc.tbs cell m0 recFrame Sd own ts (projectJob y) J (fun _ ↦ y.Rd) (outW y) (rowsQ y) ends (ClaimNull (projCalls kp)) (InRange y.buf (24 * y.n)) st.data) (hpc : st.pc = Host.addrOf (k + 272)) :
    Eventually (step1 Host.exe) (fun e ↦ ClaimNull (projCalls kp) e ∨ e.pc = Host.addrOf (k + 406) ∧ reg e.data .r13 = reg st.data .r13 ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own recFrame 8 site54 J (fun _ _ _ _ ↦ True) (Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs)) (InRange y.buf (24 * y.n)) st.data e.data ∧
      ∃ (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat), ∀ e' : MachineData, rspOf e' = rspOf e.data → e'.df = false → Kept e.data.dmem e'.dmem →
        (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.data.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 →
          ∃ pn : Nat → BitVec 64, CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 l2 (taskBlocks y pn 0 y.n ++ own) e' ∧ ∀ t < y.n, RowAt e'.dmem (y.outA t) (pn t) (y.row t)) st := by
  refine (disp_blocks H h hAr site54_ok hp Ro hro L (by decide) (by decide) hS hT (by decide) (by decide) (fun _ hx ↦ (nomatch hx)) hbud hdr hhole (claimNull_ok (proj_exits kp)) B hpc).mono fun e hx ↦
    hx.imp_right fun ⟨a1, a2, D, σ2, l2, cs, gs, ht, hk⟩ ↦ ⟨a1, a2 (.r13, .kept) (List.mem_singleton_self _), D, σ2, l2, fun e' r1 r2 r3 r4 r5 ↦ ?_⟩
  obtain ⟨hk, hQ⟩ := hk e' r1 r2 r3 r4 r5
  obtain ⟨pn, hpm, hr⟩ := rows_join ht hQ
  have hpm := hpm.append_right own
  exact ⟨pn, ProverAsm.Whir.Rec.Rounds.kept_sub hk (fun b hb ↦ hpm.mem_iff.mpr hb) (hpm.nodup_iff.mp (ProverAsm.Whir.Open.own_nodup hk)), fun t ht ↦ hr t (Nat.zero_le _) ht⟩

end

#guard_axioms project_body
#guard_axioms project_pool

end

end ProverAsm.Whir.Rec.Zero
