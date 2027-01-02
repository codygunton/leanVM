module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
public import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
public import ProverAsm.Bus.X64.Table.Jobs.Expand
import ProverAsm.Bus.X64.Table.Prove.Driver
import ProverAsm.Bus.X64.Table.Jobs.ExpMem
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith

/-!
# The job of `expand` in the body of `table_sumcheck::prove`

- `jobX`: the job, its words in the frame, its state at `v`, the slots at `s`. `In.agree`: its memory reads the job's bytes.
- `objs_kind`: where each of its objects is: a part of the frame, a held block, or read-only data of the call.
- `in_at`: its memory with `IN_TASK` cleared.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at rd_ro rd_own)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- **The job**: the environment at 1472 of the frame. -/
def jobX (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (P : Ptrs) (d : Driver) : ExpandJob where
  data := gf c.m0 1472
  view := gf c.m0 640
  run := gf c.m0 976
  isc := gf c.m0 1792
  zeroA := gf c.m0 1152
  nA := gf c.m0 1016
  mrc := gf c.m0 1808
  chunks := gf c.m0 1536
  fcl := gf c.m0 704
  blocksA := gf c.m0 1720
  form := off (recOf P i) 56
  nB := gf c.m0 1016
  colsP := sliceOf c i
  halfA := gf c.m0 1008
  widthA := gf c.m0 1304
  ent := gf c.m0 1488
  eqrP := P.eqr.1
  linV := gf c.m0 952
  linP := q
  rightsV := gf c.m0 448
  rightsP := g
  rightP j := rs.getD j 0
  groupsP := (bufOf P i).groups.1
  usedP := (bufOf P i).used.1
  colP := colP c i
  slots := s
  base := v
  T := c.T
  s := (tab d i).form
  cols := (inp c i).cols
  half := 2 ^ varAt c.a r
  eqr := d.eqr.toList

/-- The parts of the frame that the claims read: the words, and the zero vector. -/
def expFr : List (Nat × Nat) :=
  [(1472, 16), (640, 24), (976, 8), (992, 8), (1792, 16), (1016, 8), (1808, 16), (1536, 48), (704, 80), (1720, 8), (1008, 8), (1304, 8), (1496, 24), (960, 16), (456, 16), (1152, 64)]

/-- The words `vs` are in the frame from `o`. -/
def Fs (c : TCall) (m : MachineData) : Nat → List Nat → Prop
  | _, [] => True
  | o, v :: vs => FW c m o v ∧ Fs c m (o + 8) vs

/-- The region `r` is in the held blocks `own`. -/
def Hld (own : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ∃ b ∈ own, InRange b.1 b.2 q

end

public section

/-- **The job's memory is that of its bytes**: its objects, and the slots. -/
theorem _root_.ProverAsm.Bus.X64.Table.ExpandJob.In.agree [Kraken.Labels] {y : ExpandJob} {d d' : DataMem} (h : y.In d) (hd : ∀ q, InRegions y.objs q → d'.get? q = d.get? q)
    (hs : ∀ w < y.T, ∀ q, y.slotV w q → d'.get? q = d.get? q) : y.In d' := by
  have at' : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ y.objs → Same d d' a n := fun {a n} hr ↦ Same.of_range fun q hq ↦ hd q ⟨_, hr, hq⟩
  have mid : ∀ {x}, x ∈ [(y.zeroA, 64), (y.eqrP, 24 * y.eqr.length), (y.linP, 256 * y.s.lin.length), workerIdx] → x ∈ y.objs := fun h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  refine { h with words := fun x hx j hj ↦ ?_, zero := ?_, lin := ?_, rights := fun g hg ↦ ⟨?_, (h.rights g hg).2⟩, cols := fun c hc ↦ ?_, eqr := ?_, const := fun t ht ↦ ?_, idx := ?_, empty := fun w hw ↦ ?_ }
  · exact word_same (h.words x hx j hj) ((at' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))))).part _ _ (by omega))
  · exact h.zero.keep (by rw [List.length_replicate]; exact at' (mid (.head _)))
  · exact splats_keep h.lin (at' (mid (.tail _ (.tail _ (.head _)))))
  · exact splats_keep (h.rights g hg).1 (at' (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(y.s.groups[g], g), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hg), rfl⟩))))
  · have hm := at' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(y.cols[c], c), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hc), rfl⟩))))
    exact ⟨(h.cols c hc).1, (h.cols c hc).2.keep (by rw [← flat_len _ 8 (fun _ ↦ rfl) _]; exact hm)⟩
  · exact es_keep h.eqr (at' (mid (.tail _ (.head _))))
  · exact ⟨(h.const t ht).1.keep (at' (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))), (h.const t ht).2⟩
  · exact word_same h.idx ((at' (a := addrOf workerIdTlsIndexLabel) (mid (.tail _ (.tail _ (.tail _ (.head _)))))).part 8 8 (by decide))
  · exact word_same (h.empty w hw) ((Same.of_range fun q hq ↦ hs w hw q hq).head (by decide))

section
variable {c : TCall} {m : MachineData}

theorem Fs.at : ∀ {vs : List Nat} {o : Nat}, Fs c m o vs → ∀ j (hj : j < vs.length), FW c m (o + 8 * j) vs[j]
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _ :: _, _, h, 0, _ => h.1
  | v :: vs, o, h, j + 1, hj => by
    have := Fs.at h.2 j (Nat.lt_of_succ_lt_succ hj)
    rwa [show o + 8 + 8 * j = o + 8 * (j + 1) by omega] at this

theorem WordsIn.get {ws : List (Nat × BitVec 64)} (h : WordsIn c ws m) (j : Nat) {o : Nat} {x : BitVec 64} (hj : ws[j]? = some (o, x)) : FW c m o x.toNat := h.at (List.mem_of_getElem? hj)

theorem WordsIn.nat {ws : List (Nat × BitVec 64)} (h : WordsIn c ws m) (j : Nat) {o n : Nat} (hj : ws[j]? = some (o, BitVec.ofNat 64 n)) (hn : n < 2 ^ 64) : FW c m o n := by
  have := h.get j hj
  rwa [ofNat_word hn] at this

theorem hld_of {own : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} (hw : ∀ b ∈ own, NoWrap b.1 b.2) (hb : ∀ b ∈ someBlock a n, b ∈ own) {o k : Nat} (ho : o + k ≤ n) : Hld own (off a o, k) := by
  by_cases h0 : k = 0
  · subst h0
    exact ⟨by unfold NoWrap; have := (off a o).isLt; simp only; omega, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
  · have hm := hb (a, n) (by unfold someBlock; rw [ite_eq_right (by omega)]; exact .head _)
    have hw := hw _ hm
    unfold NoWrap at hw
    simp only at hw
    have e : (off a o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
    refine ⟨by unfold NoWrap; simp only; omega, fun q hq ↦ ⟨_, hm, ?_⟩⟩
    rw [inRange_iff (by simp only; omega)] at hq
    exact (inRange_iff (by simp only; omega)).mpr (by simp only at hq ⊢; omega)

theorem hld_all {own : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} (hw : ∀ b ∈ own, NoWrap b.1 b.2) (hb : ∀ b ∈ someBlock a n, b ∈ own) {k : Nat} (ho : k ≤ n) : Hld own (a, k) := by
  have := hld_of hw hb (o := 0) (k := k) (by omega)
  rwa [show off a 0 = a from BitVec.add_zero a] at this

end

section
variable [Host] {c : TCall} {r i : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

omit [Host] in
theorem pairs_len (f g : List K × Nat → Nat) : ∀ (l : List (List K)) (n : Nat), ((l.zipIdx n).flatMap fun c ↦ [f c, g c]).length = 2 * l.length
  | [], _ => rfl
  | a :: l, n => by rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, pairs_len f g l, List.length_cons, List.length_cons, List.length_cons, List.length_nil]; omega

/-- The form in the buffers of the table's record. -/
theorem Ent.form {xb : List (BitVec 64 × Nat)} (he : Entry c) (h : Ent c r i g q rs xb σ' lines P d sp bytes pv m) : FormAt m.dmem (off (recOf P i) 56) (bufOf P i) (tab d i).form ∧ i < P.bufs.length := by
  have h0 := h.act.turn
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have hT := h0.table
  rw [tabsAt_get (h6.symm ▸ hi)] at hT
  exact ⟨hT.1.form, hT.2.symm ▸ hi⟩

omit [Host] in
/-- **A buffer of the table's form** is a held block, if it is not empty. -/
theorem ent_buf (hib : i < P.bufs.length) {b : BitVec 64 × Nat}
    (hb : b ∈ ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2) :: ((bufOf P i).rights.map fun r : BitVec 64 × Nat ↦ (r.1, 32 * r.2)) ++ [((bufOf P i).groups.1, 32 * (bufOf P i).groups.2), ((bufOf P i).used.1, 8 * (bufOf P i).used.2)]) :
    ∀ x ∈ someBlock b.1 b.2, x ∈ ownE c i g q rs [] P d pv := fun x hx ↦ by
  unfold someBlock at hx
  split at hx
  · cases hx
  · obtain rfl := List.mem_singleton.mp hx
    have := Bind.bufs_mem (c := c) (pv := pv) hib (b := b) (List.mem_filter.mpr ⟨List.mem_append_left _ hb, by simp only [decide_eq_true_eq]; omega⟩)
    exact ownE_base this

omit [Host] in
/-- The tables that the claims read are constants of the call. -/
theorem expand_tables : ∀ t ∈ ExpandJob.tables, t ∈ tableRodata := by decide +kernel

section
variable (he : Entry c) (H : HomeC c) (h : Slots c r i g q rs v s σ' lines P d sp bytes pv m) (env : WordsIn c (envWs c s) m)
include he H h

omit H in
/-- The size of the weights. -/
theorem Slots.eqr_size : d.eqr.size = 2 ^ varAt c.a r := by
  have ht := h.job.buf.ent.act.turn
  obtain ⟨-, -, -, -, -, h6, -, -, h1, -, -, -, hn, -⟩ := he.pre
  rw [driverAt_eqr h6 (fun t ht ↦ ⟨(h1 t ht).2.2.1, (h1 t ht).2.2.2⟩) hn ht.words.lt ht.run, ProverAsm.Mle.eqTable_size, List.length_take]
  have hz : varAt c.a r ≤ c.a.zeta.length := by show c.a.n - 1 - r ≤ _; omega
  rw [Nat.min_eq_left hz]

/-- **Each object that the claims read** is a part of the frame that the site does not write, in a held block that no claim writes, or read-only data of the call. -/
theorem objs_kind {x : BitVec 64 × Nat} (hx : x ∈ (jobX c r i g q rs v s P d).objs) :
    (∃ o n, x = (gf c.m0 o, n) ∧ (o, n) ∈ expFr) ∨ Hld (ownE c i g q rs [] P d pv) x ∨ x ∈ inputs c ++ consts := by
  have hE := h.job.buf.ent
  have h0 := hE.act.turn
  have hi := h0.lt
  have hk := h.job.keptC H
  have hsl := (col_at he hi (Evals.Entry.inp_sizes he hi).1).2.2.2.2.2.1
  obtain ⟨hF, hib⟩ := hE.form he
  have hnw : ∀ b ∈ ownE c i g q rs [] P d pv, NoWrap b.1 b.2 := fun b hb ↦ (own_live hk (ownE_two.mem_iff.mpr (.tail _ (ownE_cons.mem_iff.mpr (.tail _ hb))))).2.1
  have hbt : ∀ b ∈ someBlock P.tables (6 * tableBytes), b ∈ ownE c i g q rs [] P d pv := fun b hb ↦ by
    unfold someBlock at hb
    rw [ite_eq_right (by decide)] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact ownE_base (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  have hent : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ ownE c i g q rs [] P d pv := fun b hb ↦ ownE_ent hb
  have hrec : ∀ o n, o + n ≤ tableBytes → Hld (ownE c i g q rs [] P d pv) (off (recOf P i) o, n) := fun o n ho ↦ by
    rw [off_off]
    refine hld_of hnw hbt ?_
    simp only [tableBytes] at ho ⊢
    omega
  have gr := fun {x} (hx : x ∈ (tab d i).form.groups.zipIdx) ↦ (by
    obtain ⟨⟨a, l⟩, t⟩ := x
    have := List.mem_zipIdx_iff_getElem?.mp hx
    obtain ⟨ht, e⟩ := List.getElem?_eq_some_iff.mp this
    exact ⟨ht, (by rw [rightOf, ← List.getElem_eq_getD (h := ht), show (tab d i).form.groups[t] = (a, l) from e] : rightOf (tab d i).form.groups t = l)⟩ : x.2 < (tab d i).form.groups.length ∧ rightOf (tab d i).form.groups x.2 = x.1.2)
  have hg := hF.groups.1.le
  have hu := hF.used.1.le
  rcases List.mem_append.mp hx with hx | hx
  swap
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact .inr (.inr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, expand_tables u hu, rfl⟩))))))
  rcases List.mem_append.mp hx with hx | hx
  swap
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := gr hy
    refine .inr (.inl (hld_all hnw (fun b hb ↦ hent b ?_) (Nat.le_refl _)))
    exact List.mem_append_right _ (right_mem (hE.len.symm ▸ h1) (by rw [h2]; exact hb))
  rcases List.mem_append.mp hx with hx | hx
  swap
  · obtain ⟨⟨col, t⟩, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t', ht', e⟩ := List.mem_iff_getElem.mp ht
    rw [List.length_zipIdx] at ht'
    rw [List.getElem_zipIdx, Nat.zero_add] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    subst e2
    have hc := (col_at he hi ht').2.2.2.2.2.2
    have e3 : col = colOf c i t' := e1.symm.trans (List.getElem_eq_getD _)
    exact .inr (.inr (List.mem_append_left _ (e3 ▸ hc)))
  rcases List.mem_append.mp hx with hx | hx
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl ⟨1152, 64, rfl, by decide⟩
    · refine .inr (.inl (hld_all (n := 24 * P.eqr.2) hnw (fun b hb ↦ ?_) (Nat.mul_le_mul_left _ h0.eqr.2.1)))
      unfold someBlock at hb
      split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ownE_base (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.head _, by simp only [decide_eq_true_eq]; omega⟩)))
    · exact .inr (.inl (hld_all hnw (fun b hb ↦ hent b (List.mem_append_left _ (List.mem_append_right _ hb))) (Nat.le_refl _)))
    · exact .inr (.inr (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))))))
  -- The words.
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have fr : ∀ {o n : Nat}, (o, n) ∈ expFr → (∃ o' n', ((gf c.m0 o, n) : BitVec 64 × Nat) = (gf c.m0 o', n') ∧ (o', n') ∈ expFr) := fun h ↦ ⟨_, _, rfl, h⟩
  have fo : ∀ {o j n : Nat}, (o + j, n) ∈ expFr → (∃ o' n', ((off (gf c.m0 o) j, n) : BitVec 64 × Nat) = (gf c.m0 o', n') ∧ (o', n') ∈ expFr) := fun {o j n} h ↦ ⟨_, _, by rw [gf_add], h⟩
  rcases List.mem_append.mp hy with hy | hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (fr (o := 1472) (n := 16) (by decide))
    · exact .inl (fr (o := 640) (n := 24) (by decide))
    · exact .inl (fr (o := 976) (n := 8) (by decide))
    · exact .inl (fo (o := 976) (j := 16) (n := 8) (by decide))
    · exact .inl (fr (o := 1792) (n := 16) (by decide))
    · exact .inl (fr (o := 1016) (n := 8) (by decide))
    · exact .inl (fr (o := 1808) (n := 16) (by decide))
    · exact .inl (fr (o := 1536) (n := 48) (by decide))
    · exact .inl (fr (o := 704) (n := 80) (by decide))
    · exact .inl (fr (o := 1720) (n := 8) (by decide))
    · exact .inl (fr (o := 1016) (n := 8) (by decide))
    · exact .inl (fr (o := 1008) (n := 8) (by decide))
    · exact .inl (fr (o := 1304) (n := 8) (by decide))
    · refine .inr (.inl ?_)
      have := hrec 88 16 (by decide)
      rwa [show off (recOf P i) 88 = off (off (recOf P i) 56) 32 from (off_off (recOf P i) 56 32).symm] at this
    · refine .inr (.inl ?_)
      have := hrec 112 16 (by decide)
      rwa [show off (recOf P i) 112 = off (off (recOf P i) 56) 56 from (off_off (recOf P i) 56 56).symm] at this
    · exact .inl (fo (o := 1488) (j := 8) (n := 24) (by decide))
    · exact .inl (fo (o := 952) (j := 8) (n := 16) (by decide))
    · exact .inl (fo (o := 448) (j := 8) (n := 16) (by decide))
    · exact .inr (.inl (hld_all (n := 8 * (bufOf P i).used.2) hnw (ent_buf hib (List.mem_append_right _ (.tail _ (.head _)))) (Nat.mul_le_mul_left _ hu)))
    · refine .inr (.inr (List.mem_append_left _ ?_))
      show (sliceOf c i, 8 * (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length]).length) ∈ _
      rw [pairs_len (fun c' : List K × Nat ↦ (colP c i c'.2).toNat) fun c' ↦ c'.1.length, ← Nat.mul_assoc]
      exact hsl
  · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨h1, h2⟩ := gr hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    have h1' : z.2 < (tab d i).form.groups.length := h1
    rcases hy with rfl | rfl
    · refine .inr (.inl (hld_of (n := 32 * (bufOf P i).groups.2) hnw (ent_buf hib (List.mem_append_right _ (.head _))) ?_))
      simp only [List.length_cons, List.length_nil]
      omega
    · refine .inr (.inl (hld_of (n := 24 * (tab d i).form.groups.length) hnw (fun b hb ↦ hent b (List.mem_append_left _ (List.mem_append_left _ hb))) ?_))
      simp only [List.length_cons, List.length_nil]
      omega

include env in
/-- **The job's memory**, with `IN_TASK` cleared. -/
theorem in_at (hem : Empties m.dmem s c.T) : (jobX c r i g q rs v s P d).In m.dmem := by
  have hE := h.job.buf.ent
  have h0 := hE.act.turn
  have hi := h0.lt
  have hk := h.job.keptC H
  obtain ⟨hF, hib⟩ := hE.form he
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hE.sizes he
  obtain ⟨f1, f2, -, f4, f5⟩ := tab_facts he h0.words.lt.le h0.run hi
  obtain ⟨n0, n1, -, hlen⟩ := Evals.Entry.inp_sizes he hi
  have ecols : (tab d i).cols.length = (inp c i).cols.length := by rw [f2, List.length_map]
  have hsz : d.eqr.size < 2 ^ 64 := by rw [h.eqr_size he]; omega
  obtain ⟨-, hT⟩ := threads_few hk
  have hT : c.T < 2 ^ 64 := by omega
  have clo := h.job.clo
  have run := h.job.run
  have bw := h.job.buf.words
  have hb0 : 0 < blocksOf c r := h.job.buf.large
  have fw : ∀ {o : Nat} {vs : List Nat}, Fs c m o vs → ∀ j (hj : j < vs.length), ProverAsm.Runtime.WordAt m.dmem (off (gf c.m0 o) (8 * j)) 8 vs[j] := fun {o vs} hf j hj ↦ by
    have : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 (o + 8 * j)) 8 _ := hf.at j hj
    rwa [gf_add] at this
  have fo : ∀ {o k : Nat} {vs : List Nat}, Fs c m (o + k) vs → ∀ j (hj : j < vs.length), ProverAsm.Runtime.WordAt m.dmem (off (off (gf c.m0 o) k) (8 * j)) 8 vs[j] := fun {o k vs} hf ↦ by
    rw [show off (gf c.m0 o) k = gf c.m0 (o + k) from (gf_add _ _ _).symm]
    exact fw hf
  have two : ∀ {a : BitVec 64} {x y : Nat}, ProverAsm.Runtime.WordAt m.dmem a 8 x → ProverAsm.Runtime.WordAt m.dmem (off a 8) 8 y → ∀ j (hj : j < [x, y].length), ProverAsm.Runtime.WordAt m.dmem (off a (8 * j)) 8 [x, y][j] := fun {a x y} h1 h2 j hj ↦
    match j, hj with
    | 0, _ => by rwa [show off a (8 * 0) = a from BitVec.add_zero a]
    | 1, _ => h2
  have ro : ∀ x ∈ inputs c ++ consts, Same c.m0.dmem m.dmem x.1 x.2 := fun x hx ↦ Same.of_range fun q hq ↦ (he.ro.now H hk ⟨x, hx, hq⟩).1
  have n16 : FW c m 1016 (inp c i).cols.length := ecols ▸ bw.nat 2 rfl (by omega)
  have hvw := (own_live hk (ownE_two.mem_iff.mpr (.tail _ (ownE_cons.mem_iff.mpr (.head _))))).2.1
  have hsw := (own_live hk (ownE_two.mem_iff.mpr (.head _))).2.1
  have hpre := he.pre
  refine
    { large := ⟨hb0, ?_⟩
      words := fun x hx ↦ ?_
      zero := fun o ho ↦ ?_
      zeroAlign := ?_
      lin := hE.lin.terms
      linAlign := by have := hE.lin.align; show q.toNat % 32 = 0; omega
      rights := fun t ht ↦ ?_
      cols := fun t ht ↦ ?_
      colLen := fun col hc ↦ ?_
      colsPos := n0
      colsFew := n1
      usedLt := f4
      covers := f5
      eqr := h0.eqr.2.2
      eqrLen := h.eqr_size he
      const := fun t ht ↦ ?_
      idx := ?_
      stateEnd := ?_
      stateAlign := by have := h.job.buf.align; show v.toNat % 32 = 0; omega
      slotsEnd := hsw
      slotsAlign := by have := h.align; show s.toNat % 32 = 0; omega
      empty := hem }
  · show 2 ^ varAt c.a r = 8 * (2 ^ varAt c.a r / 8)
    have h3 : 3 ≤ varAt c.a r := by
      by_contra hc
      have : 2 ^ varAt c.a r < 2 ^ 3 := Nat.pow_lt_pow_right (by decide) (by omega)
      have : 0 < 2 ^ varAt c.a r / 8 := hb0
      omega
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 h3
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fw ⟨env.get 6 rfl, env.get 7 rfl, trivial⟩
      · exact fw ⟨env.get 3 rfl, env.get 4 rfl, env.nat 5 rfl hT, trivial⟩
      · exact fw ⟨run.get 5 rfl, trivial⟩
      · exact fo (o := 976) (k := 16) ⟨run.get 7 rfl, trivial⟩
      · exact fw ⟨run.get 1 rfl, run.get 2 rfl, trivial⟩
      · exact fw ⟨n16, trivial⟩
      · exact fw ⟨run.get 3 rfl, run.get 4 rfl, trivial⟩
      · have e0 : off v (192 * (0 * sideOf c r i d)) = v := by rw [Nat.zero_mul]; exact BitVec.add_zero v
        have e1 : off v (192 * (1 * sideOf c r i d)) = off v (192 * sideOf c r i d) := by rw [Nat.one_mul]
        have b17 : sideOf c r i d < 2 ^ 64 := Nat.lt_trans z1 (by decide)
        have b16 : taskBlocks * widthOf i d < 2 ^ 64 := by have z : 16 * widthOf i d < 2 ^ 64 := (by have := z2; omega); exact z
        exact fw (o := 1536) (vs := [(off v (192 * (0 * sideOf c r i d))).toNat, taskBlocks * widthOf i d, sideOf c r i d, (off v (192 * (1 * sideOf c r i d))).toNat, taskBlocks * widthOf i d, sideOf c r i d])
          ⟨e0.symm ▸ clo.get 10 rfl, clo.nat 11 rfl b16, clo.nat 12 rfl b17, e1.symm ▸ clo.get 13 rfl, clo.nat 14 rfl b16, clo.nat 15 rfl b17, trivial⟩
      · exact fw ⟨clo.get 0 rfl, clo.get 1 rfl, clo.get 2 rfl, clo.get 3 rfl, (ecols ▸ clo.nat 4 rfl (by omega) : FW c m 736 (inp c i).cols.length), clo.get 5 rfl, clo.get 6 rfl, clo.get 7 rfl, clo.get 8 rfl, clo.nat 9 rfl hsz, trivial⟩
      · exact fw ⟨(bw.nat 1 rfl (Nat.lt_trans z4 (by decide)) : FW c m 1720 (blocksOf c r)), trivial⟩
      · exact fw ⟨n16, trivial⟩
      · exact fw ⟨h.job.buf.half, trivial⟩
      · exact fw ⟨hE.clo.width, trivial⟩
      · obtain ⟨⟨_, -, v2, v3, -⟩, -⟩ := hF.groups.1
        rw [off_off] at v2 v3
        exact two (ProverAsm.Bus.X64.wordAt_of_usizeAt v2) (by rw [off_off]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v3)
      · obtain ⟨⟨_, -, v2, v3, -⟩, -⟩ := hF.used.1
        rw [off_off] at v2 v3
        exact two (ProverAsm.Bus.X64.wordAt_of_usizeAt v2) (by rw [off_off]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v3)
      · exact fo (o := 1488) (k := 8) ⟨hE.clo.ent.2.1, hE.clo.ent.2.2.1, hE.clo.ent.2.2.2, trivial⟩
      · exact fo (o := 952) (k := 8) ⟨hE.lin.vec.2.1, hE.lin.vec.2.2, trivial⟩
      · exact fo (o := 448) (k := 8) ⟨hE.clo.rights.2.1, hE.clo.rights.2.2, trivial⟩
      · exact fun j hj ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (hF.used.2 j hj)
      · intro j hj
        have hj : j < (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length]).length := hj
        show ProverAsm.Runtime.WordAt m.dmem (off (sliceOf c i) (8 * j)) 8 (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length])[j]
        have hl := pairs_len (fun c' : List K × Nat ↦ (colP c i c'.2).toNat) (fun c' ↦ c'.1.length) (inp c i).cols 0
        have hj2 : j < 2 * (inp c i).cols.length := hl ▸ hj
        have ht : j / 2 < ncols c i := by show _ < (inp c i).cols.length; omega
        obtain ⟨-, a2, a3, -, -, a6, -⟩ := col_at he hi ht
        obtain ⟨p1, p2⟩ := pairs_get (fun c' : List K × Nat ↦ (colP c i c'.2).toNat) (fun c' ↦ c'.1.length) (inp c i).cols 0 (j / 2) ht
        have hr := ro _ (List.mem_append_left _ a6)
        have hn : ncols c i = (inp c i).cols.length := rfl
        rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with e | e
        · have p3 : (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length])[j]? = some (colP c i (j / 2)).toNat := by rw [e, p1, Nat.zero_add, ← e]
          rw [(List.getElem?_eq_some_iff.mp p3).2, show 8 * j = 16 * (j / 2) by omega]
          exact ProverAsm.Bus.X64.wordAt_of_usizeAt (usize_keep a2 (hr.part _ _ (by simp only; omega)))
        · have p3 : (((inp c i).cols.zipIdx).flatMap fun c' : List K × Nat ↦ [(colP c i c'.2).toNat, c'.1.length])[j]? = some (colOf c i (j / 2)).length := by
            rw [e, p2, show (2 * (j / 2) + 1) / 2 = j / 2 by omega, show (inp c i).cols[j / 2] = colOf c i (j / 2) from List.getElem_eq_getD _]
          rw [(List.getElem?_eq_some_iff.mp p3).2, show 8 * j = 16 * (j / 2) + 8 by omega]
          exact ProverAsm.Bus.X64.wordAt_of_usizeAt (usize_keep a3 (hr.part _ _ (by simp only; omega)))
    · obtain ⟨⟨⟨a, l⟩, t⟩, hz, hy⟩ := List.mem_flatMap.mp hx
      obtain ⟨ht, e⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)
      have ht : t < (tab d i).form.groups.length := ht
      have e : (tab d i).form.groups[t] = (a, l) := e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · intro j hj
        obtain rfl : j = 0 := by simpa using hj
        have := (hF.rights t ht).1
        rw [e] at this
        rw [show off (off (jobX c r i g q rs v s P d).groupsP (32 * t)) (8 * 0) = off (bufOf P i).groups.1 (32 * t) from BitVec.add_zero _]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt this
      · obtain ⟨-, a2, a3, -⟩ := hE.rights t (hE.len.symm ▸ ht)
        rw [show rightOf (tab d i).form.groups t = l by rw [rightOf, ← List.getElem_eq_getD (h := ht), e]] at a3
        exact two a2 (by rw [off_off]; exact a3)
  · have ho : o < 64 := by rwa [List.length_replicate] at ho
    have hw : ProverAsm.Runtime.WordAt m.dmem (off (gf c.m0 1152) (8 * (o / 8))) 8 0 := by
      have := fw (o := 1152) (vs := List.replicate 8 0) ⟨bw.get 3 rfl, bw.get 4 rfl, bw.get 5 rfl, bw.get 6 rfl, bw.get 7 rfl, bw.get 8 rfl, bw.get 9 rfl, bw.get 10 rfl, trivial⟩ (o / 8) (by rw [List.length_replicate]; omega)
      rwa [List.getElem_replicate] at this
    have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hw (o % 8) (Nat.mod_lt _ (by decide))
    rw [List.getElem_replicate]
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (o / 8) + o % 8 = o by omega] at this
    exact this
  · have hr0 := H.rsp
    have hd := H.depth
    have hv := H.gf_nat (o := 1152) (by decide)
    have hs : (rspOf c.m0).toNat % 16 = 8 := H.align
    have eB : LocalArea.bytes = 3840 := rfl
    show (gf c.m0 1152).toNat % 32 = 0
    unfold BodyKit.depth at hv hd
    omega
  · have ht : t < (tab d i).form.groups.length := ht
    obtain ⟨-, -, -, a4, a5⟩ := hE.rights t (hE.len.symm ▸ ht)
    have e : rightOf (tab d i).form.groups t = (tab d i).form.groups[t].2 := by rw [rightOf, ← List.getElem_eq_getD (h := ht)]
    rw [e] at a5
    exact ⟨a5, by show (rs.getD t 0).toNat % 32 = 0; omega⟩
  · have ht : t < ncols c i := ht
    obtain ⟨-, -, -, a4, -, -, a7⟩ := col_at he hi ht
    have hlb : ((colOf c i t).flatMap K.toBytes).length = 8 * (colOf c i t).length := (flat_len _ 8 (fun _ ↦ rfl) _).symm
    exact (show (inp c i).cols[t] = colOf c i t from List.getElem_eq_getD _) ▸ (⟨a4.1, a4.2.keep (by rw [hlb]; exact ro _ (List.mem_append_left _ a7))⟩ : KsAt m.dmem (colP c i t) (colOf c i t))
  · show col.length = 2 * 2 ^ varAt c.a r
    rw [hlen col hc, ← f1, hE.act.tau, Nat.pow_succ, Nat.mul_comm]
  · obtain ⟨⟨b1, b2⟩, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 t (expand_tables t ht)
    exact ⟨b1.keep (ro _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, expand_tables t ht, rfl⟩)))))), b2⟩
  · have hx := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact word_same hx.2.2 ((ro (addrOf workerIdTlsIndexLabel, 16) (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))))).part 8 8 (show 8 + 8 ≤ 16 by decide))
  · show NoWrap v (192 * (2 * sideOf c r i d))
    rw [← Nat.mul_assoc]
    exact hvw

end

end

end

#guard_axioms objs_kind
#guard_axioms in_at

end ProverAsm.Bus.X64.Table.Prove.Msg
