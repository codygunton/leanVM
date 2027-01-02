module

public import ProverAsm.Runtime.X64.Topology.Stops
public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Runtime.X64.Topology.PathBack.PopContract
public import ProverAsm.Runtime.X64.Topology.PathFwd.Contract
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Calls
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverAsm.Runtime.X64.Topology.Read.Contract
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: the calls of the cgroup quota's code

The two segments that read the cgroup's quota (`Quota1`, `Quota2`) call the file and path functions with pieces of the
frame. `PerfCores/IoKit.lean` has a callee's entry. Here are, on the state `Cr` of `PerfCores/State.lean`:

- `Pc`, `pcOk`: what such a callee writes, pieces of the frame and the statics of the file functions, and that the kept
  words of the frame are apart from them. `Cr.callF` is the return: the state, and the bytes of the blocks not taken.
- `vecW`, `Cr.vecAt`, `Cr.withVec`: a `Vec`'s header in the frame.
- `Cr.malloc`, `Cr.reserve`, `Cr.cpyB`, `Cr.cpyF`: the calls whose contracts are in other forms.
- `Cr.slot`: a walk to a call through a GOT slot. `CrLeaf.keepsW`: what a walk that writes a part of a block keeps.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff scratch_iff not_isNone_of_isSome)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The three words of a `Vec`'s header at `o` in the frame: capacity, address, length. -/
abbrev vecW (o : Nat) (c p n : BitVec 64) : List (Nat × BitVec 64) := [(o, c), (o + 8, p), (o + 16, n)]

/-- **What a callee writes for `perf_cores`**: the pieces `fs` of the frame, and the file functions' statics. -/
def Pc [Kraken.Labels] (m0 : MachineData) (fs : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  (∃ q ∈ fs, InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 q.1) q.2 p) ∨ IoG p

/-- The bytes of the blocks `L` are as they were. -/
def SameB (L : List Blk) (m m' : MachineData) : Prop := ∀ p, InBlks L p → m'.dmem.get? p = m.dmem.get? p

/-- The pieces `fs` are in the frame, and the kept words, at the offsets `ks`, are apart from them and above a call's
return address. -/
def pcOk (ks : List Nat) (fs : List (Nat × Nat)) : Bool :=
  (fs.all fun q ↦ decide (0 < q.2) && decide (q.1 + q.2 ≤ fsz)) &&
    ks.all fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz) &&
      fs.all fun q ↦ decide (o + 8 ≤ q.1) || decide (q.1 + q.2 ≤ o)

end

public section

/-- A register after a walk. -/
theorem _root_.NativeRustcX64.Sym.Match.rg [Kraken.Labels] {env : Env} {S1 : SState} {m : MachineData}
    (h : Match env S1 m) (r : Reg64) (v : Sym) (hv : S1.reg r = some v) : reg m r = v.eval env := h.regs r v hv

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop} {p : BitVec 64}

omit [Kraken.Labels] in
theorem mem_buf {c : Nat} (hn : 0 < c) : (p, c) ∈ bufBlk p c := by
  rw [bufBlk, ite_eq_right (by omega)]
  exact List.mem_singleton_self _

omit [Kraken.Labels] in
/-- A part of a callee's bytes. -/
theorem _root_.ProverAsm.Runtime.Hrk.callerBytes_part {a : BitVec 64} {n o k : Nat} (h : CallerBytes σ S m a n)
    (hk : o + k ≤ n) (ho : o < 2 ^ 64) : CallerBytes σ S m (a + BitVec.ofNat 64 o) k := by
  have h1 := Rd.sub ⟨h.1, h.2.1⟩ hk ho
  exact ⟨h1.1, h1.2, fun i hi ↦ by rw [addr_add]; exact h.2.2 _ (by omega)⟩

/-! ## The kept words, by their offsets -/

omit [Kraken.Labels] in
theorem kept_in {ks : List Nat} (h : ∀ q ∈ ex, q.1 ∈ ks) : ∀ o ∈ kept ex, o ∈ ks ++ pu.map (·.2) ++ [fsz] :=
    fun o ho ↦ by
  simp only [kept, List.mem_append] at ho ⊢
  refine ho.imp (Or.imp (fun ho ↦ ?_) id) id
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
  exact h q hq

omit [Kraken.Labels] in
/-- `pcOk` of words whose offsets are among `ks`. -/
theorem pcOk_in {ks : List Nat} {fs : List (Nat × Nat)} (h : ∀ q ∈ ex, q.1 ∈ ks)
    (hk : pcOk (ks ++ pu.map (·.2) ++ [fsz]) fs = true) : pcOk (kept ex) fs = true := by
  rw [pcOk, Bool.and_eq_true] at hk ⊢
  exact ⟨hk.1, List.all_eq_true.mpr fun o ho ↦ List.all_eq_true.mp hk.2 o (kept_in h o ho)⟩

omit [Kraken.Labels] in
/-- `missOk` of words whose offsets are among `ks`. -/
theorem missOk_in {ks : List Nat} {lim : List (Nat × Nat × Nat)} (h : ∀ q ∈ ex, q.1 ∈ ks)
    (hk : missOk (ks ++ pu.map (·.2) ++ [fsz]) lim = true) : missOk (kept ex) lim = true :=
  List.all_eq_true.mpr fun o ho ↦ List.all_eq_true.mp hk o (kept_in h o ho)

omit [Kraken.Labels] in
theorem keptOk_in {ks : List Nat} (h : ∀ q ∈ ex, q.1 ∈ ks)
    (hk : (ks ++ pu.map (·.2) ++ [fsz]).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true) : keptOk ex = true :=
  List.all_eq_true.mpr fun o ho ↦ List.all_eq_true.mp hk o (kept_in h o ho)

/-! ## A `Vec` in the frame -/

/-- The header of a `Vec` in the frame. -/
theorem Cr.vecAt {d o : Nat} {c n : BitVec 64} (h : Cr rt S σ0 tb R m0 d σ L ex m)
    (hx : ∀ q ∈ vecW o c p n, q ∈ ex) (hle : n.toNat ≤ c.toNat) :
    VecAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) p c.toNat n.toNat := by
  have w : ∀ q ∈ vecW o c p n, WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦
    h.fr.saved q (List.mem_append_left _ (hx q hq))
  refine ⟨w (o, c) (by simp), ?_, ?_, hle⟩
  · rw [addr_add]; exact w (o + 8, p) (by simp)
  · rw [addr_add]; exact w (o + 16, n) (by simp)

/-- **A callee's `Vec`**, as words of the frame. -/
theorem Cr.withVec {d o cap len : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m)
    (hv : VecAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) p cap len) :
    ∃ c n : BitVec 64, c.toNat = cap ∧ n.toNat = len ∧ n.toNat ≤ c.toNat ∧
      Cr rt S σ0 tb R m0 d σ L (vecW o c p n ++ ex) m := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  obtain ⟨c, rfl⟩ := word_reg h1
  obtain ⟨n, rfl⟩ := word_reg h3
  rw [addr_add] at h2 h3
  exact ⟨c, n, rfl, rfl, h4, h.withFr (((h.fr.add h3).add h2).add h1)⟩

/-! ## A callee's return -/

/-- **A call's return**, the callee writing pieces of the frame: the state, and the bytes of the blocks not taken. -/
theorem Cr.callF (h : Cr rt S σ0 tb R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (fs : List (Nat × Nat)) (hG : ∀ p, G p → Pc m0 fs p) (hsub : ∀ q ∈ ex', q ∈ ex) (hok : pcOk (kept ex') fs = true) :
    Cr rt S σ0 tb R m0 8 σ' (gv ++ L') ex' m2 ∧
      SameB L' m1 m2 := by
  have hF : fsz ≤ S := by omega
  rw [pcOk, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  have p1 : ∀ q ∈ fs, 0 < q.2 ∧ q.1 + q.2 ≤ fsz := fun q hq ↦ by
    have := List.all_eq_true.mp h1 q hq
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have p2 : ∀ o ∈ kept ex', (8 ≤ o ∧ o ≤ fsz) ∧ ∀ q ∈ fs, o + 8 ≤ q.1 ∨ q.1 + q.2 ≤ o := fun o ho ↦ by
    have := List.all_eq_true.mp h2 o ho
    simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] using this
  have hscr : ∀ q ∈ fs, ∀ p, InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 q.1) q.2 p → scratch m0 S p :=
      fun q hq p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    have h3 := p1 q hq
    have h4 := he.stk.1
    rw [scratch_iff h4, addr_add, fr_off he.stk hF (by omega)]
    omega
  have hret : ∀ p, scratch m0 S p → scratchRet m0 S p := fun p hp ↦ by
    rw [scratch_iff he.stk.1] at hp
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega
  refine ⟨h.call he hS e hr hL (fun p hp ↦ .inl ?_) hsub (List.all_eq_true.mpr fun o ho ↦ ?_) fun o ho i hi hg ↦ ?_,
    fun q ⟨b, hb, hq⟩ ↦ h.call_keeps he hS e hL hb hq fun hg ↦ ?_⟩
  · rcases hG p hp with ⟨q, hq, hp⟩ | hp
    · exact he.scr_ok (hscr q hq p hp)
    · exact he.io_ok hp
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact (p2 o ho).1
  · rcases hG _ hg with ⟨q, hq, hp⟩ | hp
    · have h3 := p1 q hq
      have h4 := (p2 o ho).2 q hq
      have h5 := (p2 o ho).1
      exact frame_miss he.stk hF h3.1 (by omega) (by omega) (by omega) hp
    · exact he.frame_named hF (by have := (p2 o ho).1; omega) (IoG.statics hp).named
  · have hz := h.body.zone q ⟨b, hL.mem_iff.mpr (List.mem_append_right _ hb), hq⟩
    rcases hG q hg with ⟨x, hx, hp⟩ | hp
    · exact zone_off_stack he.pre no_blk (hret q (hscr x hx q hp)) hz
    · exact he.named_zone (IoG.statics hp).named hz

omit [Kraken.Labels] in
theorem SameB.trans (h : SameB L m m1) (h' : SameB L m1 m2) : SameB L m m2 := fun p hp ↦ (h' p hp).trans (h p hp)

omit [Kraken.Labels] in
theorem SameB.sub (h : SameB L m m1) (hs : ∀ b ∈ L', b ∈ L) : SameB L' m m1 := fun p ⟨b, hb, hp⟩ ↦ h p ⟨b, hs b hb, hp⟩

/-- The state with its blocks in another order. -/
theorem Cr.reorder {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hL : L.Perm L') : Cr rt S σ0 tb R m0 d σ L' ex m :=
  h.leak (tk := []) hL

/-- **Blocks held at once share no byte.** -/
theorem Cr.apart2 {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hL : L.Perm (tk ++ L')) (hA : InBlks tk p) :
    ¬ InBlks L' p := fun ⟨b, hb, hp⟩ ↦ by
  obtain ⟨a, ha, hq⟩ := hA
  obtain ⟨K, hK⟩ := h.body.live
  have hall := hK.trans (hL.append_right _)
  have hpw := (hall.pairwise_iff (R := fun x y : Blk ↦ Apart x.1 x.2 y.1 y.2) fun h ↦ Or.symm h).mp
    h.body.at_.2.1.2.1
  have hab := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 a ha b hb
  have la := h.body.mem_live (hL.mem_iff.mpr (List.mem_append_left _ ha))
  have lb := h.body.mem_live (hL.mem_iff.mpr (List.mem_append_right _ hb))
  exact not_inRange_of_apart (h.body.at_.2.1.2.2 _ la).2.1 (h.body.at_.2.1.2.2 _ lb).2.1 hab hq hp

/-- A buffer has fewer than `2 ^ 63` bytes, and its address and length do not overflow. -/
theorem Cr.buf_lt {d c : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hb : ∀ b ∈ bufBlk p c, b ∈ L) : c < 2 ^ 63 := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · omega
  · exact Nat.lt_trans (h.body.at_.2.1.2.2 _ (h.body.mem_live (hb _ (mem_buf h0)))).2.2.2.1 (by decide)

end

/-! ## Walks -/

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L L' : List Blk}
  {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk to a call through a GOT slot.** -/
theorem Cr.slot {cuts : List Nat} {i j : Nat} {l : Label} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (slotS l) = some lv) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hl : l ∈ runtimeSyms ∨ l ∈ topoLibcSyms)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true) (lim : List (Nat × Nat × Nat))
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) (hlo : limOk fsz [] lim = true)
    (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  refine Cr.step hp hw he hS hC [] [(gotAddr l, 8)] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ ?_) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial lim hlim hlo hsub hms
    (fun _ h ↦ nomatch h) cont
  · rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact hl.elim (slot_win he.pre hC.body.at_) fun hl ↦ he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)
  · rw [List.mem_singleton] at hw
    subst hw
    exact hl.elim (slot_known hC.body.at_) fun hl ↦ he.libc_known hC.body hl

/-- **A walk that writes its frame and the part `w` of a block** leaves the blocks' other bytes as they are. -/
theorem CrLeaf.keepsW {w : Blk} {Rs : List Blk} {ret : BitVec 64} {lf : Leaf} {d : Nat}
    (h : CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [w] Rs m ret) k lf st) (he : Ent rt S σ0 tb m0)
    (hC : Cr rt S σ0 tb R m0 d σ L ex m) {q : BitVec 64} (hq : InBlks L q) (hw : ¬ InRange w.1 w.2 q) :
    st.data.dmem.get? q = m.dmem.get? q :=
  h.off q (fun hs ↦ zone_off_stack he.pre no_blk hs (hC.body.zone _ hq)) fun j x hx hn ↦ by
    rcases j with - | j
    · cases hx
      exact hw
    · refine absurd ?_ hn
      show j + 1 + 1 ∈ List.range' 2 Rs.length
      have h1 : j + 1 + 1 < ((HashSet.fr fsz m0, fsz + 8) :: ([w] ++ Rs)).length :=
        (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_cons, List.cons_append, List.nil_append] at h1
      rw [List.mem_range'_1]
      omega

/-- A walk that writes its frame only leaves the blocks as they are. -/
theorem CrLeaf.keepsL {Rs : List Blk} {ret : BitVec 64} {lf : Leaf} {d : Nat}
    (h : CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] Rs m ret) k lf st) (he : Ent rt S σ0 tb m0)
    (hC : Cr rt S σ0 tb R m0 d σ L ex m) {q : BitVec 64} (hq : InBlks L q) :
    st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨⟨a, n⟩, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact h.keeps he hC hb i hi

/-- **A walk that reads `n` bytes at `a`**, where the address is the value `s` less `z`. -/
theorem Cr.rd1 {cuts : List Nat} {i j n : Nat} {s : Sym} {z : Int} {a : BitVec 64} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [840, n] [1] [(.rsp, .ptr 0 8)] [] [] [(s, 1, z)]) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true) (hwin : Win S m0 st.data (a, n))
    (hs : s.eval (cenv m0 [] [(a, n)] st.data (Host.addrOf (k + j)).toBitVec) = a + BitVec.ofInt 64 z)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] [(a, n)] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Cr.step hp hw he hS hC [] [(a, n)] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr; exact hwin) .nil (fun _ h ↦ nomatch h)
    ⟨hC.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨hs, trivial⟩ trivial lim hlim hlo hsub hms (fun _ h ↦ nomatch h)
    cont

/-- **A walk that writes in the `n` bytes at `a`**, a part of a block, where the address is the value `s` less `z`. -/
theorem Cr.wr1 {cuts : List Nat} {i j n : Nat} {s : Sym} {z : Int} {a : BitVec 64} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [840, n] [] [(.rsp, .ptr 0 8)] [] [] [(s, 1, z)]) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true) (hwin : Win S m0 st.data (a, n))
    (hin : ∀ p, InRange a n p → InBlks L p)
    (hs : s.eval (cenv m0 [(a, n)] [] st.data (Host.addrOf (k + j)).toBitVec) = a + BitVec.ofInt 64 z)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [n] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [(a, n)] [] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Cr.step hp hw he hS hC [(a, n)] [] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr; subst hr; exact hwin) (List.pairwise_singleton _ _)
    (fun _ _ _ h ↦ nomatch h)
    ⟨hC.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨hs, trivial⟩ trivial lim hlim hlo hsub hms (fun w hw p hp ↦ by
      rw [List.mem_singleton] at hw; subst hw; exact .inr (hin p hp)) cont

/-! ## Calls -/

variable {j : Nat}

/-- **`malloc`** of `n` bytes: none, or one more block. -/
theorem Cr.malloc (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hm : MallocSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "malloc" ∧ retOf st.data = Host.addrOf (k + j)) {n : Nat}
    (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n) (hok : pcOk (kept ex) [] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ ∃ σ',
        (reg st'.data .rax = 0 ∧ Cr rt S σ0 tb R m0 8 σ' L ex st'.data) ∨
          (reg st'.data .rax ≠ 0 ∧ Cr rt S σ0 tb R m0 8 σ' ((reg st'.data .rax, n) :: L) ex st'.data)) st := by
  refine (Spec.apply (hm σ) hpc.1 ⟨(h.callPre he hS).1, by omega, (by call_rule h.fr.df)⟩).mono fun st' ⟨h1, h2, ⟨σ', h3⟩, h4⟩ ↦ ?_
  have e := Eff.of_allocated h3 h4
  rw [hdi] at e
  have hC := (h.callF he hS e h2 (.refl _) [] (fun _ h ↦ h.elim) (fun _ h ↦ h) hok).1
  refine ⟨h1.trans hpc.2, e.post.1.1, σ', ?_⟩
  by_cases hz : reg st'.data .rax = 0
  · rw [ite_eq_left hz] at hC
    exact .inl ⟨hz, hC⟩
  · rw [ite_eq_right hz] at hC
    exact .inr ⟨hz, hC⟩

/-- **`do_reserve_and_handle`** on the `Vec` at `o` of the frame: a buffer of at least `n + a` bytes whose first bytes
are the old one's, or a stop. -/
theorem Cr.reserve (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hr : ReserveStdSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! reserveStdLabel ∧ retOf st.data = Host.addrOf (k + j))
    {o n a : Nat} {c p : BitVec 64} (h8 : 8 ≤ o) (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 o)
    (hsi : (reg st.data .rsi).toNat = n) (hdx : (reg st.data .rdx).toNat = a) (hcx : reg st.data .rcx = 1#64)
    (hr8 : reg st.data .r8 = 1#64) (hlt : c.toNat < n + a) (hle : n ≤ c.toNat)
    (hbig : 2 ^ 61 ≤ a → ∃ b ∈ L, 2 ^ 61 ≤ b.2) (hL : L.Perm (bufBlk p c.toNat ++ L'))
    (hc : (o, c) ∈ ex) (hp : (o + 8, p) ∈ ex) (hsub : ∀ q ∈ ex', q ∈ ex) (hok : pcOk (kept ex') [(o, 16)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ ∃ σ' c' p', n + a ≤ c'.toNat ∧
        Cr rt S σ0 tb R m0 8 σ' (bufBlk p' c'.toNat ++ L') ((o, c') :: (o + 8, p') :: ex') st'.data ∧
        (∀ i < c.toNat, st'.data.dmem.get? (p' + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
        SameB L' st.data st'.data) ∨ TopoOut st') st := by
  have hb : ∀ b ∈ bufBlk p c.toNat, b ∈ L := fun b hb ↦ hL.mem_iff.mpr (List.mem_append_left _ hb)
  have hin : o + 16 ≤ fsz := by
    rw [pcOk, Bool.and_eq_true] at hok
    have := List.all_eq_true.mp hok.1 (o, 16) (List.mem_singleton_self _)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_lt_succ, true_and] using this
  have hw1 := h.fr.saved (o, c) (List.mem_append_left _ hc)
  have hw2 := h.fr.saved (o + 8, p) (List.mem_append_left _ hp)
  refine (stop_apply (hr σ c.toNat p) hpc.1 ⟨h.callOk he hS hL, by rw [hdi]; exact h.outOk he hS h8 (by omega),
    by rw [hdi]; exact h.offB he (by omega) (fun _ ⟨b, hb', hp⟩ ↦ ⟨b, hb b hb', hp⟩) (by omega),
    by rw [hdi]; exact hw1, by rw [hdi, addr_add]; exact hw2,
    by omega, hcx, hr8, by rw [hsi]; exact hle, by
      rw [hdx]
      exact fun ha ↦ let ⟨_, h1, h2⟩ := hbig ha; h.body.bigLive h1 h2⟩).mono fun st' hs ↦ hs.imp
      (fun ⟨h1, h2, σ', cap', p', e, w1, w2, w3, w4⟩ ↦ ?_) .stop
  rw [hdi] at e w1 w2
  rw [addr_add] at w2
  rw [hsi, hdx] at w3
  obtain ⟨c', rfl⟩ := word_reg w1
  obtain ⟨hC, hk⟩ := h.callF he hS e h2 hL [(o, 16)] (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩) hsub hok
  refine ⟨h1.trans hpc.2, e.post.1.1, σ', c', p', w3, hC.withFr ((hC.fr.add w2).add w1), fun i hi ↦ ?_, hk⟩
  have h3 := w4 i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
  have h4 := (h.bufRd (o := 0) (n := c.toNat) hb (by omega)).1 i hi
  rw [BitVec.add_zero] at h4
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h4
  rw [h3, hx]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]

/-- **`memcpy` into a block** of the function's: `n > 0` bytes, to `o` in the block of `len` bytes at `a`. -/
theorem Cr.cpyB (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hc : MemcpySpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j)) {a : BitVec 64}
    {len o n : Nat} (hL : L.Perm ([(a, len)] ++ L')) (h0 : 0 < n) (hn : o + n ≤ len)
    (hdi : reg st.data .rdi = a + BitVec.ofNat 64 o) (hdx : (reg st.data .rdx).toNat = n)
    (hs : CallerBytes σ S' st.data (reg st.data .rsi) n)
    (hso : ∀ i < n, ¬ InRange a len (reg st.data .rsi + BitVec.ofNat 64 i)) (hok : pcOk (kept ex) [] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      Cr rt S σ0 tb R m0 8 σ ([(a, len)] ++ L') ex st'.data ∧
      SameB L' st.data st'.data) st := by
  have hm : (a, len) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  have hcl := h.callOk he hS hL
  have hst := hcl.1.1.1
  have hrd := h.blkRd hm
  have hdst : Rd st.data.dmem (a + BitVec.ofNat 64 o) n := hrd.sub hn (by have := h.blk_lt hm; omega)
  have hin : ∀ i < n, InRange a len (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]; exact Hrk.inRange_at hrd.2 (by omega)
  have hsc : ∀ p, scratch st.data S' p → scratchRet st.data S' p := fun p hp ↦ by
    rw [scratch_iff hst.1] at hp
    rw [scratchRet_iff hst.1 hst.2.1]
    omega
  refine (Spec.apply hc hpc.1 ⟨⟨StackOk.mono hst (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, .of_rt (.of hcl.1.2.2 h.fr.df) hcl.1.1 fun q hq ↦ by
    rw [hdi, hdx] at hq
    obtain ⟨y, hy, rfl⟩ := inRange_off hq
    obtain ⟨i, hi, e⟩ := inRange_off (hin y hy)
    rw [e]
    exact hcl.1.1.2.2.1.1 _ (h.body.mem_live hm) i hi⟩).mono
    fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  · rw [hdi, hdx]; exact hdst.1
  · rw [hdx]; exact hs.1
  · rw [hdi, hdx]; exact hdst.2
  · rw [hdx]; exact hs.2.1
  · rw [hdi, hdx]
    refine (apart_of_off h0 h0 hs.2.1 hdst.2 fun i hi hq ↦ hso i hi ?_).symm
    obtain ⟨x, hx, e⟩ := inRange_off hq
    rw [e]
    exact hin x hx
  · rw [hdi, hdx]
    have hr := hst.2.1
    refine apart_of_off h0 (by decide) hdst.2 hr fun i hi hq ↦ ?_
    refine hcl.2.2 _ (inBlks_single.mpr (hin i hi)) ?_
    have h5 := hst.1
    have h6 := (Sym.inRange_iff (show NoWrap (rspOf st.data) 8 from hr)).mp hq
    rw [scratchRet_iff h5 hr]
    omega
  obtain ⟨hsv, hs'⟩ := memcpy_same h3
  rw [hdi, hdx] at hs'
  have e := eff_writes (G := NoG) hcl (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) hsv
    (fun p hp ↦ hs' p fun h' ↦ hp (h'.elim .inl fun h' ↦ .inr (.inr (by
      obtain ⟨x, hx, rfl⟩ := inRange_off h'
      exact inBlks_single.mpr (hin x hx))))) h4
  obtain ⟨hC, hk⟩ := h.callF he hS e h2 hL [] (fun _ h ↦ h.elim) (fun _ h ↦ h) hok
  exact ⟨h1.trans hpc.2, hsv.1, hC, hk⟩

/-- **`memcpy` into the frame**: `n > 0` bytes to the piece of `len` bytes at `o`. -/
theorem Cr.cpyF (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hc : MemcpySpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j))
    {o len n : Nat} (h0 : 0 < n) (hn : n ≤ len) (h8 : 8 ≤ o) (hl : o + len ≤ fsz)
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 o) (hdx : (reg st.data .rdx).toNat = n)
    (hs : ∀ i < n, InBlks L (reg st.data .rsi + BitVec.ofNat 64 i))
    (hsw : NoWrap (reg st.data .rsi) n) (hsub : ∀ q ∈ ex', q ∈ ex) (hok : pcOk (kept ex') [(o, len)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      Cr rt S σ0 tb R m0 8 σ L ex' st'.data ∧
      SameB L st.data st'.data) st := by
  have hF : fsz ≤ S := by omega
  have hcl := h.callOk (tk := []) he hS (.refl L)
  have hst := hcl.1.1.1
  have hout := h.outOk he hS (o := o) (n := n) h8 (by omega)
  refine (Spec.apply hc hpc.1 ⟨⟨StackOk.mono hst (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, .of_rt (.of hcl.1.2.2 h.fr.df) hcl.1.1 fun q hq ↦ by
    rw [hdi, hdx] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hout.1.2.2 i hi).1⟩).mono
    fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  · rw [hdi, hdx]; exact hout.1.1
  · rw [hdx]; exact fun i hi ↦ (h.body.blk_byte (hs i hi)).1
  · rw [hdi, hdx]; exact hout.1.2.1
  · rw [hdx]; exact hsw
  · rw [hdi, hdx]
    refine (apart_of_off h0 h0 hsw hout.1.2.1 fun i hi hq ↦ ?_).symm
    obtain ⟨x, hx, e⟩ := inRange_off hq
    rw [addr_add] at e
    exact zone_off_stack he.pre no_blk (e ▸ frame_scr he.stk hF (i := o + x) (by omega)) (h.body.zone _ (hs i hi))
  · rw [hdi, hdx]
    refine .inr ?_
    have h5 := fr_off he.stk hF (o := o) (by omega)
    rw [show rspOf st.data = HashSet.fr fsz m0 from h.rsp0, h5, fr_toNat he.stk hF]
    omega
  obtain ⟨hsv, hs'⟩ := memcpy_same h3
  rw [hdi, hdx] at hs'
  have e := eff_writes (L := []) (G := InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n) hcl (fun p hp ↦ by
      obtain ⟨x, hx, rfl⟩ := inRange_off hp
      exact ⟨hout.1.1 x hx, fun hz ↦ hz.elim (hout.1.2.2 x hx).1 fun hz ↦
        hz.elim (not_isNone_of_isSome (hout.1.1 x hx)) not_inBlks_nil⟩)
    (fun l hl i hi ↦ hout.2 l hl i hi) hsv (fun p hp ↦ hs' p fun h' ↦ hp (h'.elim .inl fun h' ↦ .inr (.inl h'))) h4
  obtain ⟨hC, hk⟩ := h.callF he hS e h2 (.refl _) [(o, len)] (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _,
    Nat.lt_of_lt_of_le hq hn⟩) hsub hok
  exact ⟨h1.trans hpc.2, hsv.1, hC, hk⟩

end

/-! ## A store into the frame -/

/-- **A stretch that writes a piece of the frame** where no word is kept. -/
theorem Cr.wrF [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
    {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {cl : List Reg64} {V : BitVec 64 → Prop} {o len : Nat}
    (h : Cr rt S σ0 tb R m0 8 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hk : Wr cl V m m1)
    (hr : cl.contains .rsp = false) (hV : ∀ p, V p → InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 o) len p)
    (hok : pcOk (kept ex) [(o, len)] = true) : Cr rt S σ0 tb R m0 8 σ L ex m1 ∧ SameB L m m1 := by
  rw [pcOk, Bool.and_eq_true] at hok
  have h1 : 0 < len ∧ o + len ≤ fsz := by
    have := List.all_eq_true.mp hok.1 (o, len) (List.mem_singleton_self _)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hs1 := he.stk.1
  have hscr : ∀ p, V p → scratch m0 S p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off (hV p hp)
    rw [scratch_iff hs1, addr_add, fr_off he.stk hS (by omega)]
    omega
  have hoff : ∀ p, V p → ¬ InBlks L p := fun p hp hq ↦ by
    refine zone_off_stack he.pre no_blk ?_ (h.body.zone p hq)
    have := (scratch_iff hs1).mp (hscr p hp)
    rw [scratchRet_iff hs1 he.stk.2.1]
    omega
  refine ⟨⟨h.body.write he.wr hk.kept hk.same fun p hp ↦ .inl (.inl (hscr p hp)), ⟨(hk.regs .rsp hr).trans h.fr.rsp,
    fun q hq ↦ ?_, fun _ h ↦ (nomatch h), hk.df.trans h.fr.df⟩, fun h0 ↦ random_of_same (fun p hp ↦ hk.same p fun hq ↦
      (he.scr_ok (hscr p hq)).2 hp) (h.rnd h0)⟩, fun p hp ↦ hk.same p fun hq ↦ hoff p hq hp⟩
  have hq1 : q.1 ∈ kept ex := by
    simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
    simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
    · exact .inl (.inl ⟨q, hq, rfl⟩)
    · exact .inl (.inr ⟨x, hx, rfl⟩)
    · exact .inr rfl
  have h2 := List.all_eq_true.mp hok.2 _ hq1
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true] at h2
  refine (h.fr.saved q hq).of_agree fun i hi ↦ hk.same _ fun hp ↦ ?_
  rw [addr_add] at hp
  exact frame_miss he.stk hS h1.1 (by omega) (by omega) (by omega) (hV _ hp)

/-! ## Division -/

/-- **A division** of the word in RAX by the register `r`, RDX zero: RAX and RDX change. -/
theorem div_run [Host] {k i : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.TopologyPerfCores.code k) {w : Width}
    (hw : w = .W32 ∨ w = .W64) {r : Reg64} (hd : ProverX64V3Clmul.Pool.TopologyPerfCores.code[i]? = some (divDir w r))
    {st : MachineState} (hdx : reg st.data .rdx = 0#64)
    (hr : low w (reg st.data r) ≠ 0) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i + 1) ∧ Kp [.rax, .rdx] st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  change pc = Host.addrOf (k + i) at hpc
  subst hpc
  let v : Nat → BitVec 64 := fun n ↦ if n = 0 then udivW w (m.regs.get64 .rax) (m.regs.get64 r) else
    umodW w (m.regs.get64 .rax) (m.regs.get64 r)
  have hm : Match (Env.ofMachine m [] v 0) (init [] []) m :=
    match_ofMachine trivial trivial trivial trivial (aliases := []) trivial
  have hwf : (Env.ofMachine m [] v 0).WFRo := wfRo_split [] [] rfl rfl (fun _ h ↦ nomatch h) .nil fun _ h ↦ nomatch h
  refine (step_div hw (i := 0) (j := 1) (placed_infix hp hd) hm (by
    rw [show m.regs.get64 .rdx = 0#64 from hdx]; rcases hw with rfl | rfl <;> rfl) hr rfl rfl).mono
    fun st' ⟨h1, h2⟩ ↦ ⟨h1, h2.dmem_eq_ro hwf rfl, h2.df, fun q hq ↦ ?_⟩
  refine h2.regs q (.reg q) ?_
  cases q <;> first | (exact absurd hq (by decide)) | rfl

end

end ProverAsm.Runtime.Topo.PerfCores
