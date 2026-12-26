module

public import ProverAsm.Runtime.X64.Topology.IoEnv
public import ProverAsm.Runtime.X64.Topology.PerfCores.Segments

/-!
# `perf_cores`: a call of a file function

The file functions of std take the image facts, buffers off the named bytes, and write the statics `IoG`
(`Topology/IoContract.lean`). Here `perf_cores`' state `Cr` gives that:

- `Cr.keys`, `Cr.io`: the image facts at a call, and the entry of a file function;
- `Cr.outN`, `Cr.offB`: a piece of the frame as its result; `Cr.imgC`, `Cr.bufC`: an image's constant and a part of a
  buffer as its argument;
- `Cr.ioCall`: its return, where it wrote a piece of the frame and `IoG`;
- `CrLeaf.word`, `Cr.addW`: a word that a walk or a call left in the frame.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratch_iff stackOk_mapped not_isNone_of_isSome)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' d : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop} {p : BitVec 64}

/-! ## The kept words, by their offsets -/

omit [Kraken.Labels] in
/-- `missOk` on the words at the offsets `ks`: what they hold does not matter. -/
theorem miss_of (ks : List Nat) {lim : List (Nat × Nat × Nat)} (hk : ex.map (·.1) = ks)
    (h : missOk (ks ++ pu.map (·.2) ++ [fsz]) lim = true) : missOk (kept ex) lim = true := by
  subst hk
  exact h

omit [Kraken.Labels] in
theorem keptOk_of (ks : List Nat) (hk : ex.map (·.1) = ks)
    (h : (ks ++ pu.map (·.2) ++ [fsz]).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) : keptOk ex = true := by
  subst hk
  exact h

/-! ## The named bytes -/

theorem Ent.frame_named (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    ¬ Named tb (HashSet.fr fsz m0 + BitVec.ofNat 64 o) := fun h ↦
  (he.keys.named h).2.1 (frame_scr he.stk hS ho)

/-- A named byte is not the function's to find. -/
theorem Ent.named_zone (he : Ent rt S σ0 tb m0) (h : Named tb p) : ¬ Zone σ0 [] m0 p := by
  obtain ⟨h1, -, h3⟩ := he.keys.named h
  exact fun h' ↦ h'.elim h3 fun h' ↦ h'.elim (not_isNone_of_isSome h1) not_inBlks_nil

/-- The statics that the file functions write are the function's to write, and none of `hashmap_random_keys`'. -/
theorem Ent.io_ok (he : Ent rt S σ0 tb m0) (h : IoG p) : WrC S tb m0 p ∧ ¬ Stat p := by
  rcases h with h | h
  · exact he.osf_ok h
  · exact ⟨.inr (.inr (.inr (.inl h))), fun ⟨r, hr, hq⟩ ↦ (he.std.2.2 p ⟨_, statx_std, h⟩).2.2
      (.inr (.inr ⟨r, hrkRegions_write (List.mem_append_left _ hr), hq⟩))⟩

theorem core_static {m : MachineData} (h : CoreWrites tb m p) : Statics tb p := by
  rcases h with h | h | h | ⟨-, h | ⟨w, hw, h⟩⟩
  · exact .inl ⟨_, osf_mem, h⟩
  · exact .inr (.inr (Nat.lt_of_lt_of_le h (by decide)))
  · exact .inr (.inl ⟨_, statx_std, h⟩)
  · exact .inr (.inr h)
  · exact .inl ⟨w, hw, h⟩

/-! ## A file function's entry -/

/-- **The image facts at a call.** -/
theorem Cr.keys (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    TopoKeys S' σ tb m :=
  h.body.keys (j := fsz) he.pre he.keys (fun _ h ↦ absurd h not_inBlks_nil)
    (fun _ hp ↦ hp.elim .inl fun hp ↦ .inr (.inr (core_static hp))) (h.rnd he.random.1) h.rsp0 hS (h.callPre he hS).2.2

/-- **The entry of a file function** that takes the blocks `tk`. -/
theorem Cr.io (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hL : L.Perm (tk ++ L')) : IoOk rt S' σ tb tk m :=
  ⟨h.callOk he hS hL, h.keys he hS, fun _ ⟨b, hb, hp⟩ hn ↦
    he.named_zone hn (h.body.zone _ ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩)⟩

/-- **A piece of the frame** as a file function's result. -/
theorem Cr.outN (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {o n : Nat}
    (h8 : 8 ≤ o) (hn : o + n ≤ fsz + 8) : OutN σ S' tb m (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n :=
  ⟨h.outOk he hS h8 hn, fun i hi ↦ by
    rw [addr_add]
    exact he.frame_named (Nat.le_trans (Nat.le_add_right _ _) hS) (by omega)⟩

/-- The frame is in none of the function's blocks. -/
theorem Cr.offB (h : Cr rt S σ0 tb R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (ht : ∀ p, InBlks tk p → InBlks L p) {o n : Nat} (hn : o + n ≤ fsz + 8) :
    OffB tk (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n := fun i hi hq ↦ by
  rw [addr_add] at hq
  exact zone_off_stack he.pre no_blk (frame_scr he.stk hS (by omega)) (h.body.zone _ (ht _ hq))

/-- **A region of the image** at a callee's entry. -/
theorem Cr.imgC (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {r : Blk}
    (hr : r ∈ topoImageReads) : CallerBytes σ S' m r.1 r.2 := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  exact h.body.callerBytes (j := fsz) he.pre h.rsp0 hS ⟨h1, h2, fun i hi ↦
    ⟨(h3 _ (inRange_at h2 hi)).2.1, (h3 _ (inRange_at h2 hi)).1⟩⟩ fun _ _ ↦ not_inBlks_nil

/-- A byte of the image is as it was at the entry. -/
theorem Ent.img_get (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ topoImageReads) {i : Nat} (hi : i < r.2) :
    m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
  let h := he.img_still hr (inRange_at (he.img.1 r hr).2.1 hi)
  hB.get_eq h.1 h.2

/-! ## A buffer -/

/-- **A part of a buffer** is data memory. -/
theorem Cr.bufRd (h : Cr rt S σ0 tb R m0 d σ L ex m) {p : BitVec 64} {cap o n : Nat}
    (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : o + n ≤ cap) : Rd m.dmem (p + BitVec.ofNat 64 o) n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt (BitVec.isLt _)⟩
  · have hm : (p, cap) ∈ L := hb _ (by
      rw [bufBlk, ite_eq_right (by omega)]
      exact List.mem_singleton_self _)
    have := h.blk_lt hm
    exact (h.blkRd hm).sub hn (by omega)

/-- **A part of a buffer** at a callee's entry; it is shorter than `2 ^ 63` bytes. -/
theorem Cr.bufC (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {p : BitVec 64}
    {cap o n : Nat} (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : o + n ≤ cap) :
    CallerBytes σ S' m (p + BitVec.ofNat 64 o) n ∧ n < 2 ^ 63 := by
  obtain ⟨h1, h2⟩ := h.bufRd hb hn
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact ⟨⟨h1, h2, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, by decide⟩
  · have hm : (p, cap) ∈ L := hb _ (by
      rw [bufBlk, ite_eq_right (by omega)]
      exact List.mem_singleton_self _)
    have hc := h.body.blk (j := fsz) he.pre no_blk h.rsp0 hS hm
    have h3 := (h.body.at_.2.1.2.2 _ (h.body.mem_live hm)).2.2.2.1
    simp only at h3
    refine ⟨⟨h1, h2, fun i hi ↦ ?_⟩, by omega⟩
    rw [addr_add]
    exact hc.2.2 _ (by omega)

/-! ## A file function's return -/

/-- **A call that wrote `n` bytes of the frame at `o`, and `IoG`.** -/
theorem Cr.ioCall (h : Cr rt S σ0 tb R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {o n : Nat}
    (hn : o + n ≤ fsz) (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n p ∨ IoG p) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hks : keptOk ex' = true) (hms : missOk (kept ex') [(0, o, o + n)] = true) :
    Cr rt S σ0 tb R m0 8 σ' (gv ++ L') ex' m2 := by
  have hF : fsz ≤ S := Nat.le_trans (Nat.le_add_right _ _) hS
  have hfz : fsz = 832 := rfl
  have h1 := he.stk.1
  have hfo := fr_off he.stk hF (o := o) (by omega)
  refine h.call he hS e hr hL (fun p hp ↦ .inl ?_) hsub hks fun q hq i hi hg ↦ ?_
  · rcases hG p hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      refine he.scr_ok ((scratch_iff h1).mpr ?_)
      rw [addr_add, fr_off he.stk hF (by omega)]
      omega
    · exact he.io_ok hp
  · have h2 := List.all_eq_true.mp hms q hq
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      not_true_eq_false, false_or, decide_eq_true_eq] at h2
    rcases hG _ hg with hg | hg
    · rcases Nat.eq_zero_or_pos n with rfl | h0
      · exact Nat.not_lt_zero _ hg
      · exact frame_miss he.stk hF h0 (by omega) (by omega) (by omega) hg
    · exact he.frame_named hF (by omega) (IoG.statics hg).named

/-- One more kept word. -/
theorem Cr.addW (h : Cr rt S σ0 tb R m0 d σ L ex m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat) : Cr rt S σ0 tb R m0 d σ L ((o, x) :: ex) m
        :=
  h.withFr (h.fr.add hw)

/-- The function forgets blocks. -/
theorem Cr.leak (h : Cr rt S σ0 tb R m0 d σ L ex m) (hL : L.Perm (tk ++ L')) : Cr rt S σ0 tb R m0 d σ L' ex m :=
  ⟨h.body.leak hL, h.fr, h.rnd⟩

omit [Kraken.Labels] in
/-- A word of 8 bytes is a register's value. -/
theorem word_reg {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : ∃ x : BitVec 64, x.toNat = v :=
  ⟨BitVec.ofNat 64 v, nlit (by
    rw [← h.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))⟩

/-- **A 16-byte slot of the frame**, as an aligned load or store asks. -/
theorem Ent.al16 (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {env : Env} (hb : env.base 0 = HashSet.fr fsz m0) (o : Nat)
    (ho : o < fsz + 8) (h : (o + 8) % 16 = 0) :
    ((Sym.bin .and .W64 (.ptr 0 (o : Int)) (.lit 15)).eval env).toNat < 1 := by
  have h1 := he.call.2.2
  have h2 := he.stk.1
  have hfz : fsz = 832 := rfl
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hb, BitVec.ofInt_natCast, BitVec.toNat_and, fr_off he.stk hS ho, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by
    decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

section
variable [Host] {rt : Runtime} {S k d : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 m : MachineData}
  {ex : List (Nat × BitVec 64)} {Ws Rs : List Blk} {ret : BitVec 64} {lf : Leaf} {st : MachineState}

/-- **A word that a walk wrote into the frame.** -/
theorem CrLeaf.word (h : CrLeaf rt S σ0 tb R m0 σ L ex (cenv m0 Ws Rs m ret) k lf st) {o : Nat} (ho : o + 8 ≤ fsz + 8)
    {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + i) lf.S.mem = some (v, i)) {x : BitVec 64}
    (hx : v.eval (cenv m0 Ws Rs m ret) = x) :
    WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat := by
  subst hx
  exact word_written h.hm (r := 0) (sz := fsz + 8) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

/-- A byte that a walk wrote. -/
theorem byte_written {env : Env} {S1 : SState} {m : MachineData} (hm : Match env S1 m) {r o n i : Nat} {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S1.mem = some (v, i)) (hi : i < n) :
    m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i) := by
  have h := hm.bytesAt_write hb hle hw i (by simpa using hi)
  rw [addr_add] at h
  simpa only [List.getElem_map, List.getElem_range] using h

end

end

end ProverAsm.Runtime.Topo.PerfCores
