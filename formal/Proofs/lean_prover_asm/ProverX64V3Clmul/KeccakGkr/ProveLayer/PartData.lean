module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSlots
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SiteRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
import ProverAsm.Heavy

/-!
# The job of `pack_products_buckets` in `prove_layer` (x86-64)

- `JobFile`, `WitM`: what the job needs of the linked file and of the witness in memory, besides the entry's facts;
- `partE`, `partM`: the job's pointers and its inputs; `partIn_of`: at `603` memory holds the job (`PartIn`);
- `partRd_src`: where a byte that the job reads is: in the frame, in a block of the run, or one that the call only reads.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Callees (startsOf)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What the job needs of the linked file** besides the entry's facts. -/
structure JobFile [Kraken.Labels] (c : LCall) : Prop where
  free : ImgFree c
  idx : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  vtN : NoWrap (addrOf partK.vt) (vtableCall + 8)
  cellNw : NoWrap c.X.cell 8

/-- **The witness in memory** as the job reads it: `V`, with the blocks that the tasks ask for. -/
structure WitM [Kraken.Labels] (c : LCall) (P : Nat) (V : WitLayer.WitV) : Prop where
  at_ : WitLayer.WitAt c.wit V c.m0.dmem
  rd : ∀ q, WitLayer.WitFp c.wit V q → c.Rd q
  has : ∀ r ≤ 24, ∀ g < 2 ^ (P - 5), WitLayer.HasBlock V r g ∧ ∀ i, WitLayer.blocksOf V r g i = (c.w.layer r g i).toBitVec

/-- **The job's pointers.** -/
def partE (c : LCall) (rounds wt ob sb q : BitVec 64) : PartEnv where
  env := c.l + 4944#64
  view := c.l + 11472#64
  run := c.l + 3816#64
  fold := c.l + 3024#64
  slots := q
  layer := c.l + 1104#64
  rounds := rounds
  wit := c.wit
  groups := c.l + 5328#64
  order := ob
  starts := sb
  weightsV := c.l + 2448#64
  weights := wt

/-- **The job's inputs.** -/
def partM (c : LCall) (P d : Nat) (V : WitLayer.WitV) : PartModel where
  T := c.X.T
  rounds := [12 - d, 24 - d]
  written := c.w.written
  lg := P + 4
  V := V
  ord := fun g ↦ ordOf (digF c g)
  st := fun g ↦ startsOf (digF c g)
  wt := fun j ↦ lE (taskW (eqF c) c.w.written (2 ^ (P - 5)) j)
  nW := c.tk P

/-- **Where the job's bytes are**: in the frame above the site's slots, in a block of the run, or among those that the call only reads. -/
def JSrc [Kraken.Labels] (c : LCall) (bl : List Region) (x : BitVec 64) : Prop := (∃ o, 1000 ≤ o ∧ o < 74480 ∧ x = c.l + BitVec.ofNat 64 o) ∨ (∃ b ∈ bl, InRange b.1 b.2 x) ∨ RoB c x

end

public section

section
variable [Kraken.Labels] {c : LCall} {P d : Nat} {V : WitLayer.WitV}

omit [Kraken.Labels] in
theorem partM_nBlocks (h : 5 ≤ P) : (partM c P d V).nBlocks = 2 ^ (P - 5) := by
  show 2 ^ (P + 4) / 512 = _
  rw [show P + 4 = P - 5 + 9 by omega, Nat.pow_add]
  exact Nat.mul_div_cancel _ (by decide)

omit [Kraken.Labels] in
theorem partM_ord (g p : Nat) : (partM c P d V).ord g p = ordOf (digF c g) p := by simp only [partM]

omit [Kraken.Labels] in
theorem partM_st (g p : Nat) : (partM c P d V).st g p = startsOf (digF c g) p := by simp only [partM]

omit [Kraken.Labels] in
theorem partM_held (h : 5 ≤ P) : (partM c P d V).held = heldOf c.w.written (2 ^ (P - 5)) := by
  unfold PartModel.held heldOf
  rw [partM_nBlocks h]
  rfl

omit [Kraken.Labels] in
theorem partM_tasks (h : 5 ≤ P) : (partM c P d V).tasks = c.tk P := by
  unfold PartModel.tasks
  rw [partM_held h]
  rfl

end

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {m : MachineData} {P d : Nat} {V : WitLayer.WitV} {rounds wt ob sb q : BitVec 64}

theorem partFit (J : JobFile c) : SiteFit partK := ⟨rfl, by decide, by decide +kernel, J.vtN⟩

omit [Kraken.Labels] in
/-- A constant of the job is the file's. -/
theorem lcpi_img {n : Nat} (hn : n ∈ lcpiNs) : (lcpi n, lcpiBytes n) ∈ proveImageAll.tables ∧ (lcpiAl n = true → (lcpi n, (lcpiBytes n).length) ∈ proveImageAll.aligns) := by
  have h : ∀ n ∈ lcpiNs, (lcpi n, lcpiBytes n) ∈ proveImageAll.tables ∧ (lcpiAl n = true → (lcpi n, (lcpiBytes n).length) ∈ proveImageAll.aligns) := by decide +kernel
  exact h n hn

theorem idx_img : (addrOf workerIdTlsIndexLabel, 16) ∈ proveImageAll.fixed :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨workerIdTlsIndexLabel, by decide +kernel, rfl⟩))

/-- **Where a byte that the job reads is.** -/
theorem partRd_src (he : LEntry c) (N : Nums c P d) (J : JobFile c) (W : WitM c P V) {x : BitVec 64} (h : PartRd (partE c rounds wt ob sb q) (partM c P d V) x) : JSrc c (blG c P rounds wt ob sb) x := by
  have fr : ∀ {o n : Nat}, InRange (c.l + BitVec.ofNat 64 o) n x → 1000 ≤ o → o + n ≤ 74480 → ∃ o, 1000 ≤ o ∧ o < 74480 ∧ x = c.l + BitVec.ofNat 64 o := fun {o n} h h1 h2 ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    exact ⟨o + j, by omega, by omega, Prove.add_add_ofNat ..⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (fr (o := 4944) h (by decide) (by decide))
  · exact .inl (fr (o := 11472) h (by decide) (by decide))
  · exact .inl (fr (o := 3832) (by rw [show (3832 : Nat) = 3816 + 16 from rfl, ← Prove.add_add_ofNat]; exact h) (by decide) (by decide))
  · exact .inl (fr (o := 3024) h (by decide) (by decide))
  · exact .inl (fr (o := 1104) h (by decide) (by decide))
  · exact .inl (fr (o := 5328) h (by decide) (by decide))
  · exact .inl (fr (o := 2448) h (by decide) (by decide))
  · exact .inr (.inl ⟨(rounds, 16), by simp, h⟩)
  · exact .inr (.inl ⟨(ob, 76800), by simp, h⟩)
  · exact .inr (.inl ⟨(sb, 12336), by simp, h⟩)
  · exact .inr (.inl ⟨(wt, 24 * c.tk P), by simp, h⟩)
  · exact .inr (.inr (.of_img he J.free ⟨_, idx_img, h⟩))
  · obtain ⟨n, hn, h⟩ := h
    exact .inr (.inr (.of_img he J.free ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, (lcpi_img hn).1, rfl⟩))), h⟩))
  · exact .inr (.inr (.of_rd he N.rd (W.rd x h)))

end

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {k P d S S' : Nat} {V : WitLayer.WitV} {rounds wt ob sb q : BitVec 64}

omit [Host] in
/-- `order` has positions only. -/
theorem ordOf_lt (ds : Nat → Nat) (x : Nat) : ordOf ds x < 1600 := by
  have h : ∀ n ≤ 1600, ∀ x, (ordF ds n).1 x < 1600 := by
    intro n
    induction n with
    | zero => intro _ x; rw [ordF_zero]; exact (by decide : 0 < 1600)
    | succ n ih =>
      intro hn x
      rw [ordF_succ]
      show Function.update (ordF ds n).1 ((ordF ds n).2 (ds n)) n x < 1600
      by_cases hx : x = (ordF ds n).2 (ds n)
      · subst hx; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hx]; exact ih (by omega) x
  have e : (ordF ds LeanVM.Protocol.Verifier.keccakBits).1 x = ordOf ds x := congrFun (ordF_all ds) x
  rw [← e]
  exact h _ (Nat.le_of_eq bits1600) x

/-- **Where a byte of the job is**, as the site needs it. -/
theorem jsrc_site (J : JobFile c) (he : LEntry c) (H : At603 k c P d rounds wt ob sb q lines σc st) {x : BitVec 64} (h : JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x) : SiteByte partK c lines σc st.data x := by
  rcases h with ⟨o, h1, h2, rfl⟩ | ⟨b, hb, h⟩ | h
  · have h3 : ∀ s ∈ partK.slots, o < s.1 ∨ s.1 + s.2.1 ≤ o := fun s hs ↦ .inr (by
      have : ∀ s ∈ partK.slots, s.1 + s.2.1 ≤ 1000 := by decide
      have := this s hs
      omega)
    exact site_frame (partFit J) he H.at_.run (Nat.le_trans (by decide) h1) h2 h3
  · exact site_block (partFit J) he H.at_.run hb h
  · exact site_ro (partFit J) he H.at_.run h

/-- **The job at `603`**, in a memory `e` that has the same bytes of the job. -/
theorem partIn_of (he : LEntry c) (N : Nums c P d) (J : JobFile c) (W : WitM c P V) (H : At603 k c P d rounds wt ob sb q lines σc st) (h1 : partFrame + S' ≤ S) (h2 : c.rt.budget ≤ S') (h3 : 16 ≤ S') {e : DataMem}
    (hg : ∀ x, JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x → e.get? x = st.data.dmem.get? x) : PartIn c.rt S S' (partE c rounds wt ob sb q) (partM c P d V) e := by
  have hf := he.frameOk.1
  have hb : ∀ {o : Nat}, o < 74480 → (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o := fun h ↦ hf.base_add h
  have htop : c.l.toNat + 74480 ≤ 2 ^ 64 := hf.top
  have hT64 : 1 ≤ c.X.T := by obtain ⟨_, _, _, _, _, _, h⟩ := H.at_.run.disp.pub.topo; exact h
  have fw : ∀ {a b : Nat} {v : BitVec 64}, (a + b, v) ∈ Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob) → 1000 ≤ a + b → a + b + 8 ≤ 74480 → WordAt e (c.l + BitVec.ofNat 64 a + BitVec.ofNat 64 b) 8 v.toNat := fun {a b v} hm h1 h2 ↦ by
    rw [Prove.add_add_ofNat]
    exact (H.words _ hm).of_agree fun i hi ↦ hg _ (.inl ⟨a + b + i, by omega, by omega, Prove.add_add_ofNat ..⟩)
  have fw0 : ∀ {a : Nat} {v : BitVec 64}, (a, v) ∈ Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ W471 c P rounds wt ob) → 1000 ≤ a → a + 8 ≤ 74480 → WordAt e (c.l + BitVec.ofNat 64 a) 8 v.toNat := fun {a v} hm h1 h2 ↦
    (H.words _ hm).of_agree fun i hi ↦ hg _ (.inl ⟨a + i, by omega, by omega, Prove.add_add_ofNat ..⟩)
  have bw : ∀ {b : Region} {u n v : Nat}, b ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb → u + n ≤ b.2 → WordAt st.data.dmem (b.1 + BitVec.ofNat 64 u) n v → WordAt e (b.1 + BitVec.ofNat 64 u) n v := fun {b u n v} hm h hw ↦
    hw.of_agree fun i hi ↦ hg _ (.inr (.inl ⟨b, hm, by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)⟩))
  have ro : ∀ {x}, RoB c x → e.get? x = c.m0.dmem.get? x := fun h ↦ (hg _ (.inr (.inr h))).trans (H.at_.run.ro_get he h).1
  have nf : ∀ {o n : Nat}, o + n ≤ 74480 → 0 < n → NoWrap (c.l + BitVec.ofNat 64 o) n := fun h h0 ↦ by unfold NoWrap; rw [hb (by omega)]; omega
  have nb : ∀ b ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb, NoWrap b.1 b.2 := fun b h ↦ (H.at_.run.block_reg he h).2.2.1
  have cb : ∀ {n}, n ∈ lcpiNs → ∀ i < (lcpiBytes n).length, RoB c (addrOf (lcpi n) + BitVec.ofNat 64 i) := fun {n} hn i hi ↦
    .of_img he J.free ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, (lcpi_img hn).1, rfl⟩))), inRange_of_lt _ hi⟩
  have ib : ∀ i < 16, RoB c (addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ↦ .of_img he J.free ⟨_, idx_img, inRange_of_lt _ hi⟩
  have t64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hnw := N.written
  have hn46 := nb_lt N.high
  have hhl := held_le hnw
  have hT2 : c.X.T < 2 ^ 64 := by have := nb _ (List.mem_cons_self ..); unfold NoWrap at this; simp only at this; omega
  have wb : ∀ i < 88, RoB c (c.wit + BitVec.ofNat 64 i) := fun i hi ↦ .of_rd he N.rd (N.wit.2 i hi)
  have hV : V.written = c.w.written := by
    have h := W.at_.2.2.2.2.1
    have h' := (Round.wordAt_of_kw h).2.symm.trans ((LRun.entry he).wit_words he N).2.2.2
    rwa [t64 W.at_.2.2.2.2.2.1] at h'
  have hP := N.low
  have hP' := N.high
  have sm : ∀ x, PartRd (partE c rounds wt ob sb q) (partM c P d V) x → JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x := fun x h ↦
    (partRd_src he N J W h).imp_right fun h ↦ h.imp_left fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩
  have hq0 : ∀ {x}, InRange q (128 * c.X.T) x → SiteByte partK c lines σc st.data x := fun h ↦ jsrc_site J he H (.inr (.inl ⟨_, List.mem_cons_self .., h⟩))
  have hmap : ∀ x, JSrc c ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x → (e.get? x).isSome := fun x h ↦ by rw [hg x h]; exact (jsrc_site J he H h).map
  have hd := N.step.2
  refine
    { room := h1
      budget := h2
      call := h3
      env := ⟨fw0 (a := 4944) (v := c.l + 11472#64) (by simp [Wsl]) (by decide) (by decide), fw (a := 4944) (b := 8) (v := c.l + 3816#64) (by simp [Wsl]) (by decide) (by decide)⟩
      view := ⟨fw0 (a := 11472) (v := q) (by simp [Wsl]) (by decide) (by decide), fw (a := 11472) (b := 8) (v := 1#64) (by simp [Wsl]) (by decide) (by decide), by
        have := fw (a := 11472) (b := 16) (v := BitVec.ofNat 64 c.X.T) (by simp [Wsl]) (by decide) (by decide)
        rwa [t64 hT2] at this⟩
      run := fw (a := 3816) (b := 16) (v := c.l + 3024#64) (by simp [Wjob]) (by decide) (by decide)
      fold := ⟨fw0 (a := 3024) (v := c.l + 1104#64) (by simp [Wjob]) (by decide) (by decide), fw (a := 3024) (b := 8) (v := c.l + 5328#64) (by simp [Wjob]) (by decide) (by decide),
        fw (a := 3024) (b := 16) (v := c.l + 2448#64) (by simp [Wjob]) (by decide) (by decide)⟩
      layer := ⟨fw (a := 1104) (b := 8) (v := rounds) (by simp [W471, W132]) (by decide) (by decide), fw (a := 1104) (b := 16) (v := 2#64) (by simp [W471, W132]) (by decide) (by decide),
        fw (a := 1104) (b := 24) (v := c.wit) (by simp [W471, W132]) (by decide) (by decide)⟩
      wit := ?_
      rounds := fun s hs ↦ ?_
      groups := ⟨fw (a := 5328) (b := 8) (v := ob) (by simp [Wjob]) (by decide) (by decide), fw (a := 5328) (b := 16) (v := 24#64) (by simp [Wjob]) (by decide) (by decide),
        fw (a := 5328) (b := 32) (v := sb) (by simp [Wjob]) (by decide) (by decide), fw (a := 5328) (b := 40) (v := 24#64) (by simp [Wjob]) (by decide) (by decide)⟩
      order := fun g hg' p hp ↦ ?_
      starts := fun g hg' v hv ↦ ?_
      weightsV := ⟨fw (a := 2448) (b := 8) (v := wt) (by simp [W471]) (by decide) (by decide), by
        have := fw (a := 2448) (b := 16) (v := BitVec.ofNat 64 (c.tk P)) (by simp [W471]) (by decide) (by decide)
        rwa [t64 (by show 2 * _ < _; omega)] at this⟩
      weights := fun j hj ↦ ?_
      witAt := ⟨WitLayer.witFrame c.wit V c.m0.dmem e W.at_ fun x hx ↦ ro (.of_rd he N.rd (W.rd x hx)), hV⟩
      blocks := fun t ht ↦ ?_
      digits := fun g _ ↦ ⟨fun v hv ↦ ?_, ?_, fun p hp ↦ ?_⟩
      enough := Nat.le_of_eq (partM_tasks hP)
      tls := ⟨fun i hi ↦ by rw [ro (ib i hi)]; exact (ib i hi).map, J.idx.of_agree fun i hi ↦ ?_⟩
      consts := fun n hn ↦ ?_
      fit := ⟨by rw [partM_tasks hP]; show 2 * _ < _; omega, by show c.w.written < _; omega⟩
      noWrap := ?_
      mapped := fun x hx ↦ hmap x (sm x hx)
      slotsMapped := fun i hi ↦ hmap _ (.inr (.inl ⟨_, List.mem_cons_self .., inRange_of_lt _ hi⟩))
      slotsApart := fun x hx hr ↦ ?_
      slotsGot := fun x hx ⟨l, hl, _, hin⟩ ↦ ?_
      empty := fun w hw ↦ ?_ }
  · -- the witness's two numbers
    refine ⟨?_, ?_, by show P + 4 < 64; omega⟩
    · exact (((LRun.entry he).wit_words he N).2.2).of_agree fun i hi ↦ by rw [Prove.add_add_ofNat]; exact ro (wb _ (by omega))
    · have h8 := (((LRun.entry he).wit_words he N).1).of_agree (d' := e) fun i hi ↦ by rw [Prove.add_add_ofNat]; exact ro (wb _ (by omega))
      refine wordAt_of_digits (by show P + 4 < 256 ^ 1; omega) fun i hi ↦ ?_
      exact h8.byte (by omega)
  · obtain ⟨r0, r1⟩ := H.data.rounds
    have hs : s < 2 := hs
    have hm : (rounds, 16) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := by simp
    interval_cases s
    · exact bw (b := (rounds, 16)) (u := 0) hm (by show 0 + 8 ≤ 16; decide) (by rw [show (rounds, 16).1 + BitVec.ofNat 64 0 = rounds from BitVec.add_zero _]; exact r0)
    · exact bw (b := (rounds, 16)) (u := 8) hm (by show 8 + 8 ≤ 16; decide) r1
  · have hg' : g < 24 := hg'
    have hp : p < 1600 := hp
    have h := (H.data.groups g hg').2 p hp
    rw [Prove.add_add_ofNat] at h
    rw [partM_ord]
    exact bw (b := (ob, 76800)) (u := 3200 * g + 2 * p) (by simp) (by show 3200 * g + 2 * p + 2 ≤ 76800; omega) h
  · have hg' : g < 24 := hg'
    have hv : v < 257 := by omega
    have h := (H.data.groups g hg').1 v hv
    rw [Prove.add_add_ofNat] at h
    rw [partM_st]
    exact bw (b := (sb, 12336)) (u := 514 * g + 2 * v) (by simp) (by show 514 * g + 2 * v + 2 ≤ 12336; omega) h
  · have hj : j < c.tk P := hj
    obtain ⟨g1, g2, g3⟩ := H.data.weights j hj
    have hm : (wt, 24 * c.tk P) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := by simp
    have g : ∀ u < 24, e.get? (wt + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 u) = st.data.dmem.get? (wt + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 u) := fun u hu ↦ by
      rw [Prove.add_add_ofNat]; exact hg _ (.inr (.inl ⟨_, hm, inRange_of_lt _ (by show _ < 24 * c.tk P; omega)⟩))
    refine ⟨Round.word_kw (g1.of_agree fun i hi ↦ g i (by omega)), Round.word_kw (g2.of_agree fun i hi ↦ ?_), Round.word_kw (g3.of_agree fun i hi ↦ ?_)⟩
    · have := g (8 + i) (by omega)
      rwa [← Prove.add_add_ofNat] at this
    · have := g (16 + i) (by omega)
      rwa [← Prove.add_add_ofNat] at this
  · rw [partM_tasks hP] at ht
    have hh0 := held_pos hnw (Nat.pow_pos (show 0 < 2 by decide) (n := P - 5))
    have hh : (partM c P d V).held = heldOf c.w.written (2 ^ (P - 5)) := partM_held hP
    rw [hh]
    refine (W.has _ ?_ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hh0) hhl)).1
    have : t / heldOf c.w.written (2 ^ (P - 5)) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    show [12 - d, 24 - d].getD _ 0 ≤ 24
    interval_cases t / heldOf c.w.written (2 ^ (P - 5))
    · show 12 - d ≤ 24; omega
    · show 24 - d ≤ 24; omega
  · rw [partM_st, partM_st]
    exact ProverAsm.Model.KeccakGkr.Callees.startsOf_mono _ (Nat.le_succ _) (Nat.succ_le_of_lt hv)
  · rw [partM_st]
    exact (startsOf_le (digF c g) (w := 256) (Nat.le_refl 256)).trans (Nat.le_of_eq bits1600)
  · rw [partM_ord]
    exact ordOf_lt _ _
  · rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + i) from Prove.add_add_ofNat .., ro (ib _ (by omega))]
  · obtain ⟨i1, i2⟩ := lcpi_img hn
    have h1 := (he.image.1.table (lcpi n, lcpiBytes n) i1).1
    have h2 := he.link.noWrap (addrOf (lcpi n), (lcpiBytes n).length) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, i1, rfl⟩)))))
    have h3 := fun ha ↦ he.link.align (lcpi n, (lcpiBytes n).length) (i2 ha)
    exact ⟨fun i hi ↦ (ro (cb hn i hi)).trans (h1 i hi), h2, h3⟩
  · have hm := fun b h ↦ nb b (List.mem_cons_of_mem _ h)
    refine ⟨nf (o := 4944) (by decide) (by decide), nf (o := 11472) (by decide) (by decide), ?_, nf (o := 3024) (by decide) (by decide), nf (o := 1104) (by decide) (by decide), nf (o := 5328) (by decide) (by decide), nf (o := 2448) (by decide) (by decide),
      hm (rounds, 16) (by simp), hm (ob, 76800) (by simp), hm (sb, 12336) (by simp), hm (wt, 24 * c.tk P) (by simp), ?_, nb _ (List.mem_cons_self ..), ?_⟩
    · rw [show (partE c rounds wt ob sb q).run + 16#64 = c.l + BitVec.ofNat 64 3832 from Prove.add_add_ofNat c.l 3816 16]; exact nf (by decide) (by decide)
    · exact he.link.noWrap _ (List.mem_append_left _ idx_img)
    · have h88 : NoWrap c.wit 88 := N.wit.1
      show NoWrap (c.wit + BitVec.ofNat 64 64) 24
      unfold NoWrap at h88 ⊢
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · have hx : InRange q (128 * c.X.T) x := hx
    have R := H.at_.run
    have hqb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := List.mem_cons_self ..
    rcases partRd_src he N J W hr with ⟨o, _, ho, rfl⟩ | ⟨b, hb, h⟩ | h
    · exact (R.block_off he hqb hx).1 (he.stk_ret (hf.frame_stack ho))
    · exact R.head_off he hb h hx
    · exact h.prov ((R.blocks _ hqb).2.2 x hx)
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    exact (H.at_.run.got_off he hl hi).2.2.2 _ (H.at_.run.blocks _ (List.mem_cons_self ..)).1 hx
  · show wordOf e (q + BitVec.ofNat 64 (128 * w)) 8 = 18446744073709551615
    have hw : w < c.X.T := hw
    exact (bw (b := (q, 128 * c.X.T)) (u := 128 * w) (List.mem_cons_self ..) (by show _ ≤ 128 * c.X.T; omega) (H.empty w hw)).2

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
