module

public import ProverAsm.Bus.X64.Products.Build.Site
public import ProverAsm.Bus.X64.Products.Two.Job
public import ProverAsm.Bus.X64.Products.Chunks.Confined
public import ProverAsm.Bus.X64.Products.Build.Model
import ProverAsm.Bus.X64.Products.Chunks.Facts
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Kit.SiteEntry
import ProverAsm.Bus.X64.Products.Kit.Jobs
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Confined
import ProverAsm.Heavy

/-!
# A tree's levels: the job of `next_level`

- `levelView`: the job's chunks. `LevelEnv`: the words of the frame that the trampoline reads.
- `level_good`, `level_byte`: the job's memory at the store that sets `IN_TASK`, and that the claims may use its bytes.
- `chunks_vals`, `chunks_all`: the block after the claims has the products of the full rows.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Two (jobRo)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The job**: chunks of 512 products into the block at `q`, from the level at `cp` of `N` scalars. -/
def levelView (m0 : MachineData) (q cp : BitVec 64) (N : Nat) : ChunksView :=
  ⟨gf m0 992, gf m0 2336, gf m0 1808, q, 512, N / 4, [(gf m0 2336, (gf m0 2944).toNat), (gf m0 2944, (gf m0 1728).toNat), (gf m0 1728, cp.toNat), (off (gf m0 1728) 8, N)]⟩

/-- The words of the frame that the trampoline reads. -/
structure LevelEnv (m0 : MachineData) (q cp : BitVec 64) (N : Nat) (m : MachineData) : Prop where
  w992 : FW m0 m 992 (gf m0 2336).toNat
  w2344 : FW m0 m 2344 (gf m0 1808).toNat
  w1808 : FW m0 m 1808 q.toNat
  w1816 : FW m0 m 1816 512
  w1824 : FW m0 m 1824 (N / 4)
  w2336 : FW m0 m 2336 (gf m0 2944).toNat
  w2944 : FW m0 m 2944 (gf m0 1728).toNat
  w1728 : FW m0 m 1728 cp.toNat
  w1736 : FW m0 m 1736 N

/-- What the claims read of the level. -/
def levelIn (cp : BitVec 64) (N : Nat) (x : BitVec 64) : Prop := InRange cp (24 * N) x

/-- The pieces of the frame that the job reads. -/
def levelFr : List (Nat × Nat) := [(992, 8), (2336, 16), (1808, 24), (2944, 8), (1728, 16)]

/-- The products of task `t`, as the job's contract takes them. -/
def levelVals (cur : List E) (y : ChunksView) (t : Nat) : List E := (mulPairsA (mulPairsA (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))))).toList

end

public section

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T f : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m s : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q cp x : BitVec 64} {N : Nat} {bq bc : BitVec 64 × Nat}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m)
include H h

/-- **The job's bytes besides the file's are the function's own**: in its frame, at none of the words that the site writes, or in a held block. -/
theorem level_mine (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hq : bq ∈ own) (hc : bc ∈ own) (iq : ∀ x, InRange q (24 * (N / 4)) x → InRange bq.1 bq.2 x) (ic : ∀ x, levelIn cp N x → InRange bc.1 bc.2 x)
    (hx : (levelView m0 q cp N).J x ∨ levelIn cp N x) :
    Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW levelSite (gf m0 0) x := by
  have h1 := H.rsp
  have h3 := H.depth
  have h4 := H.room
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have frw : FrW levelSite (gf m0 0) x → ∃ r ∈ levelSite.frW, (gf m0 0).toNat + r.1 ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat + r.1 + r.2 := fun ⟨r, hr, hin⟩ ↦ by
    have hb := (by decide : ∀ r ∈ levelSite.frW, r.1 + r.2 ≤ 3072) r hr
    have e : (gf m0 0 + BitVec.ofNat 64 r.1).toNat = (gf m0 0).toNat + r.1 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hin
    exact ⟨r, hr, hin⟩
  have blk : ∀ b ∈ own, InRange b.1 b.2 x → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW levelSite (gf m0 0) x := fun b hb hin ↦ by
    have hs := h.own_stk H hb hin
    refine ⟨.inr (.inr ⟨b, hb, hin⟩), fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact hs (H.stkR.mpr (by omega))
    · obtain ⟨r, hr, a1, a2⟩ := frw hx
      have hb := (by decide : ∀ r ∈ levelSite.frW, r.1 + r.2 ≤ 3072) r hr
      exact hs (H.stkR.mpr (by omega))
  have fr : (∃ r ∈ levelFr, InRange (gf m0 r.1) r.2 x) → Mine S rw own m0 x ∧ ¬ ((gf m0 0).toNat - (Sd + drainFrame + 8) ≤ x.toNat ∧ x.toNat < (gf m0 0).toNat) ∧ ¬ FrW levelSite (gf m0 0) x := fun ⟨r, hr, hin⟩ ↦ by
    obtain ⟨b1, b2⟩ := (by decide : ∀ r ∈ levelFr, r.1 + r.2 ≤ 3072 ∧ ∀ r' ∈ levelSite.frW, r'.1 + r'.2 ≤ r.1) r hr
    obtain ⟨i, hi, rfl, i1, i2⟩ := gf_in hin b1
    have e := H.gf_nat (o := i) (by omega)
    refine ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩, fun hx ↦ by omega, fun hx ↦ ?_⟩
    · have := (H.pushes (by omega)).mp hx
      omega
    · obtain ⟨r', hr', a1, a2⟩ := frw hx
      have := b2 r' hr'
      omega
  have sub : ∀ {o z n : Nat}, InRange (gf m0 (o + z)) 8 x → z + 8 ≤ n → InRange (gf m0 o) n x := fun {o z n} hin hz ↦ by
    obtain ⟨hin⟩ : Nonempty (InRange (off (gf m0 o) z) 8 x) := ⟨by rw [off, ← gf_add]; exact hin⟩
    have h1 : (x - off (gf m0 o) z).toNat < 8 := hin
    have e : x = gf m0 o + BitVec.ofNat 64 (z + (x - off (gf m0 o) z).toNat) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact eq_add_off.symm
    rw [e]; exact inRange_lt' (by omega)
  rcases hx with (hx | ⟨w, hw, hx⟩) | hx
  · exact blk _ hq (iq x hx)
  · simp only [ChunksView.words, levelView, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact fr ⟨(992, 8), by decide, hx⟩
    · exact fr ⟨(2336, 16), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(1808, 24), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(1808, 24), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(1808, 24), by decide, sub (z := 16) (by rw [gf_add]; exact hx) (by decide)⟩
    · exact fr ⟨(2336, 16), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(2944, 8), by decide, hx⟩
    · exact fr ⟨(1728, 16), by decide, sub (z := 0) hx (by decide)⟩
    · exact fr ⟨(1728, 16), by decide, sub (z := 8) (by rw [gf_add]; exact hx) (by decide)⟩
  · exact blk _ hc (ic x hx)

/-- **The job's memory** at a state `s` that differs from the cut `m` in `IN_TASK` alone. -/
theorem level_good (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hf : 8 ≤ f) (hfS : f ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (hT : TablesAt m0 S productsRodata)
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hq : bq ∈ own) (hc : bc ∈ own) (hne : bc ≠ bq) (iq : ∀ x, InRange q (24 * (N / 4)) x → InRange bq.1 bq.2 x) (ic : ∀ x, levelIn cp N x → InRange bc.1 bc.2 x)
    (hqn : q.toNat + 24 * (N / 4) < 2 ^ 64) (V : LevelEnv m0 q cp N m) {cur : List E} (hl : cur.length = N) (hP : EsAt m.dmem cp cur) :
    (levelView m0 q cp N).Good (fun d ↦ EsAt d cp cur) (levelIn cp N) s.dmem := by
  have mine : ∀ {x}, ((levelView m0 q cp N).J x ∨ levelIn cp N x) → Mine S rw own m0 x := fun hx ↦ (level_mine (Sd := Sd) H h hS hq hc iq ic hx).1
  have keep : ∀ x, x ≠ tb + addrOf inTaskDtpoffLabel → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ hs.same x hx
  have km : ∀ x, Mine S rw own m0 x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (h.mine H (by have := H.room; omega) hx).2.2.2.2
  have kr : ∀ x, InRegions jobRo x → s.dmem.get? x = m.dmem.get? x := fun x hx ↦ keep x (R.free x hx).2.2.2
  have stk : ∀ {o n : Nat} {x}, o + n ≤ 3072 → InRange (gf m0 o) n x → ¬ (levelView m0 q cp N).Dst x := fun ho hx hx' ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hx ho
    exact h.own_stk H hq (iq _ hx') (gf_slot H hi)
  have wd : ∀ {o v : Nat}, o + 8 ≤ 3072 → FW m0 m o v → (∀ i < 8, Mine S rw own m0 (gf m0 o + BitVec.ofNat 64 i)) → WordAt s.dmem (gf m0 o) 8 v ∧ (gf m0 o).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (levelView m0 q cp N).Dst (gf m0 o + BitVec.ofNat 64 i) := fun ho hw hm ↦
    ⟨hw.of_agree fun i hi ↦ km _ (hm i hi), gf_wrap H ho, fun i hi ↦ stk ho (inRange_lt' hi)⟩
  have wd2 : ∀ {o z v : Nat}, o + z + 8 ≤ 3072 → FW m0 m (o + z) v → (∀ i < 8, Mine S rw own m0 (off (gf m0 o) z + BitVec.ofNat 64 i)) →
      WordAt s.dmem (off (gf m0 o) z) 8 v ∧ (off (gf m0 o) z).toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬ (levelView m0 q cp N).Dst (off (gf m0 o) z + BitVec.ofNat 64 i) := fun {o z v} ho hw hm ↦ by
    have e : off (gf m0 o) z = gf m0 (o + z) := (gf_add m0 o z).symm
    rw [e] at hm ⊢
    exact wd ho hw hm
  have T1 := (R.sub (ts' := tableRegions productsRodata) fun _ h ↦ List.mem_append_left _ h).tablesAt (Sr := 0) H h hf (by omega) hT
  refine ⟨⟨fun w hw ↦ ?_, fun i hi ↦ ?_, hqn, (by decide : 0 < 512), gf_wrap H (by decide), gf_wrap H (by decide)⟩, fun t ht ↦ ?_, fun d hd ↦ Ag.es hP fun i hi ↦ ?_, fun x hx ↦ ?_⟩
  · have mw := fun i (hi : i < 8) ↦ mine (x := w.1 + BitVec.ofNat 64 i) (.inl (.inr ⟨w, hw, inRange_lt' hi⟩))
    simp only [ChunksView.words, levelView, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact wd (o := 992) (by decide) V.w992 mw
    · exact wd2 (o := 2336) (z := 8) (by decide) V.w2344 mw
    · exact wd (o := 1808) (by decide) V.w1808 mw
    · exact wd2 (o := 1808) (z := 8) (by decide) V.w1816 mw
    · exact wd2 (o := 1808) (z := 16) (by decide) V.w1824 mw
    · exact wd (o := 2336) (by decide) V.w2336 mw
    · exact wd (o := 2944) (by decide) V.w2944 mw
    · exact wd (o := 1728) (by decide) V.w1728 mw
    · exact wd2 (o := 1728) (z := 8) (by decide) V.w1736 mw
  · have hx : InRange q (24 * (N / 4)) (q + BitVec.ofNat 64 i) := inRange_lt' hi
    show (s.dmem.get? (q + BitVec.ofNat 64 i)).isSome
    rw [km _ (mine (.inl (.inl hx)))]
    exact h.mine_map H (.inr (.inr ⟨_, hq, iq _ hx⟩))
  · obtain ⟨⟨t1, t2⟩, -, t3, -⟩ := T1 t ht
    refine ⟨fun i hi ↦ ?_, t3, t2⟩
    rw [kr _ ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), inRange_lt' hi⟩]
    exact t1 i hi
  · have hx : levelIn cp N (cp + BitVec.ofNat 64 i) := inRange_lt' (by rw [← hl]; exact hi)
    exact (hd _ hx).trans (km _ (mine (.inr hx)))
  · intro hd
    rcases hx with hx | ⟨r, hr, hx⟩
    · exact hne (own_eq h hc hq (ic x hx) (iq x hd))
    · exact Two.ro_slots H h R (mine (.inl (.inl hd))) ⟨r, List.mem_append_left _ hr, hx⟩

/-- **Each byte of the job may be used by the claims** of the dispatch, whose site is `levelSite`. -/
theorem level_byte (h' : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own m) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks rw m0 jobRo) (O : OffPool σ T pool wp cell sc m0 jobRo)
    (G : ∀ r ∈ jobRo, GotApart r.1 r.2) (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hq : bq ∈ own) (hc : bc ∈ own) (iq : ∀ x, InRange q (24 * (N / 4)) x → InRange bq.1 bq.2 x) (ic : ∀ x, levelIn cp N x → InRange bc.1 bc.2 x) :
    ∀ x, (levelView m0 q cp N).Bytes (levelIn cp N) x → JobByte levelSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun x hx ↦ by
  have own' : ((levelView m0 q cp N).J x ∨ levelIn cp N x) → JobByte levelSite σ' T pool wp cell { sc with lines := lines } (topOf m0 m) (gf m0 0) Sd lines σ' s x := fun hx ↦ by
    obtain ⟨a1, a2, a3⟩ := level_mine (Sd := Sd) H h hS hq hc iq ic hx
    exact h'.mine_byte H hS hs a1 a2 a3
  rcases hx with hx | ⟨r, hr, hx⟩ | hx
  · exact own' (.inl hx)
  · exact RoAt.job_byte H h' R O G hS (by decide) hs ⟨r, List.mem_append_left _ hr, hx⟩
  · exact own' (.inr hx)

end

/-! ## The block after the claims -/

/-- **Each chunk holds its task's values** after claims that tile the tasks. -/
theorem chunks_vals {y : ChunksView} {vals : Nat → List E} (hF : y.Fits vals) (hnw : y.dst.toNat + 24 * y.len < 2 ^ 64) {T : Nat} {cs : List Claim} {d d' : DataMem} (hc : Tiles T 0 y.tasks cs)
    (h : ∀ q, y.Dst q → d'.get? q = (runClaims (y.eff vals) cs d).get? q) {t : Nat} (ht : t < y.tasks) : EsAt d' (off y.dst (24 * (y.chunk t).1)) (vals t) := by
  have key : ∀ q, y.ChunkAt t q → d'.get? q = some (y.byte vals t q) := fun q hq ↦ by
    rw [h q (ChunksView.chunkAt_dst hq), (runClaims_chunks hF hnw hc d q).2 t (Nat.zero_le _) ht hq]
  have hlen : ((vals t).flatMap E.toBytes).length = 24 * (y.chunk t).2 := by rw [ChunksView.length_flatMap_toBytes, hF t]
  have hle := ChunksView.chunk_snd_le y t
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap
    rw [hF t]
    by_cases h0 : (y.chunk t).2 = 0
    · rw [h0]; exact Nat.le_of_lt (off y.dst _).isLt
    · rw [show (off y.dst (24 * (y.chunk t).1)).toNat = _ from Sym.toNat_add_ofNat _ _ (by omega)]
      omega
  have hin : InRange (off y.dst (24 * (y.chunk t).1)) (24 * (y.chunk t).2) (off y.dst (24 * (y.chunk t).1) + BitVec.ofNat 64 i) := inRange_lt' (by omega)
  have h0 : 0 < (y.chunk t).2 := by omega
  have hk := ChunksView.chunk_fst_lt_pow hnw h0
  have e : (off y.dst (24 * (y.chunk t).1) + BitVec.ofNat 64 i - y.dst).toNat - 24 * (y.chunk t).1 = i := by
    rw [show off y.dst (24 * (y.chunk t).1) = y.dst + BitVec.ofNat 64 (24 * (y.chunk t).1) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
  rw [key _ ((ChunksView.inRange_chunk_iff hnw).mp hin), ChunksView.byte, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The chunks are the full rows' products.** -/
theorem chunks_all {m0 : MachineData} {q cp : BitVec 64} {cur : List E} {d : DataMem} (hq : q.toNat + 24 * (cur.length / 4) < 2 ^ 64)
    (h : ∀ t < (levelView m0 q cp cur.length).tasks, EsAt d (off q (24 * ((levelView m0 q cp cur.length).chunk t).1)) (levelVals cur (levelView m0 q cp cur.length) t)) : EsAt d q (rowsOf cur) := by
  refine esAt_of_words (by rw [length_rowsOf]; exact Nat.le_of_lt hq) fun e he m hm ↦ ?_
  rw [length_rowsOf] at he
  have c1 : ((levelView m0 q cp cur.length).chunk (e / 512)).1 = 512 * (e / 512) := rfl
  have c2 : ((levelView m0 q cp cur.length).chunk (e / 512)).2 = min 512 (cur.length / 4 - 512 * (e / 512)) := rfl
  have ht : e / 512 < (levelView m0 q cp cur.length).tasks := by
    show e / 512 < (cur.length / 4 + 512 - 1) / 512
    omega
  have h1 := h _ ht
  rw [levelVals, c1, c2, vals_eq cur (by omega)] at h1
  have h2 := esAt_words h1 (e := e % 512) (m := m) (by rw [List.length_map, List.length_range]; omega) hm
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (512 * (e / 512)) + (24 * (e % 512) + 8 * m) = 24 * e + 8 * m by omega] at h2
  have e1 : ((List.range (min 512 (cur.length / 4 - 512 * (e / 512)))).map fun i ↦ ProverAsm.Model.Gkr.prod4 cur.toArray (512 * (e / 512) + i)).getD (e % 512) 0 = (rowsOf cur).getD e 0 := by
    rw [rowsOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega), List.getElem?_range he]
    show ProverAsm.Model.Gkr.prod4 cur.toArray (512 * (e / 512) + e % 512) = _
    rw [Nat.div_add_mod]; rfl
  rw [e1] at h2
  exact h2

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.level_good
#guard_axioms ProverAsm.Bus.X64.Products.Build.level_byte
