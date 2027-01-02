module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Acc
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.AccWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.Acc
import ProverAsm.Bus.X64.Table.Prove.Join
import all ProverAsm.Bus.X64.Table.Prove.Bind.Sum
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Slots
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.BodyKit.Heap
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table: the groups are summed up, and the slots are freed (4451 to 4489)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Word `j` of the sums of four groups. -/
def upW (f : Nat → BitVec 64) (j : Nat) : BitVec 64 := f (48 * (j / 12) + 12 * 0 + j % 12) ^^^ f (48 * (j / 12) + 12 * 1 + j % 12) ^^^ f (48 * (j / 12) + 12 * 2 + j % 12) ^^^ f (48 * (j / 12) + 12 * 3 + j % 12)

/-- **The accumulators before the reduction** (4489). -/
structure Folding [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (y : Nat → BitVec 64)
    (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a r) { weighted c r i d rk with state := some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv m
  many : 4 ≤ varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  len : FW c m 160 (2 * (2 ^ varAt c.a r / 16) * (tabOf c.a r i d).form.width)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  r15 : reg m .r15 = recOf P i
  regs : ∀ p ∈ sumR6, ∀ j < 8, lane64 (m.zmms.get512 p.2) j = four (fun t ↦ y (4 * p.1 + t)) j
  mem : ∀ t < 4, FW c m (96 + 8 * t) (y (8 + t)).toNat

end

public section
variable [Host] {c : TCall} {k r i Sf : Nat} {X : State} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m : MachineData}

/-- The ranges of the frame that are written while `free` is called. -/
def upL : List (Nat × Nat) := [(96, 128), (192, 224), (480, 512), (384, 416), (256, 288), (576, 608)]

omit [Host] in
theorem den_sumUp (b : Nat → BitVec 64) (j : Nat) : den b (sumUp j) = upW b j := by
  show den b [(0, .v _), (0, .v _), (0, .v _), (0, .v _)] = _
  rw [den_cons, den_cons, den_cons, den_cons]
  show (b _ <<< 0) ^^^ ((b _ <<< 0) ^^^ ((b _ <<< 0) ^^^ ((b _ <<< 0) ^^^ 0#64))) = _
  simp only [BitVec.shiftLeft_zero, BitVec.xor_zero, upW, BitVec.xor_assoc]

omit [Host] in
/-- A register's words at a leaf whose check is `vecTerms`. -/
theorem vec_leaf [Kraken.Labels] {env : Env} {S : SState} {m1 : MachineData} {e : List (Sym × List Term)} {b : Nat → BitVec 64} {t : Nat → List Term} {r : RegMm} (hm : Match env S m1) (he : ∀ p ∈ e, p.1.eval env = den b p.2) (h : vecTerms S e r t = true) :
    ∀ j < 8, lane64 (m1.zmms.get512 r) j = four (fun j ↦ den b (t j)) j := fun j hj ↦ by
  unfold vecTerms at h
  split at h
  · rename_i ls hls
    have h2 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    split at h2
    · rename_i l hl
      rw [hm.vregs r ls hls j (by show 64 * j < 512; omega), nfB_sound he hl, eq_of_addT (of_decide_eq_true h2)]
      unfold four
      split <;> rfl
    · cases h2
  · cases h

/-- **The sums of the groups, and `free`.** -/
theorem free_slots (he : Entry c) (hp : Placed tableCode k) (hfr : FreeSpec c.rt Sf) (hSf : Sf + 3840 + 112 ≤ c.S) {e : DataMem} {n : Nat} :
    Stretch k 4451 (Adding c r i X q σ' lines P d rk sp bytes pv e n) (At k 4489 fun m ↦ ∃ σ'', Folding c r i X σ'' lines P d rk sp bytes pv (upW (sumW e q n)) m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.st.kept
  obtain ⟨hT0, hT⟩ := threads_few hk
  have hsm : "free" ∈ runtimeSyms := by decide
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  let F := sumW e q n
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), q, BitVec.ofNat 64 c.T, gotAddr "free", 0, 0] ++ (List.range 96).map F
  have hrs : upT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  have far : ∀ j < 96, gh c vs (26 + j) = F j := fun j hj ↦ gh_far (hd := [_, _, _, _, _, _, _]) hj
  have bnd := frame_bounds (A := upT) (k := k) (g := gh c vs) (st := ⟨m, Host.addrOf (k + 4451)⟩) H hrs (bs := accB) (by decide)
  refine table_walk (A := upT) (st := ⟨m, _⟩) H hk h.st.held.rounds.body.rbp hp wUp hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.st.r15, h.st.r12, h.st.r14, trivial⟩
    (allOf_mk fun w hw ↦ ?_) ⟨rfl, trivial⟩ trivial (fun x hx ↦ ?_) (bs := accB) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(96, 128)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨0, upL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact frame_in H hrs (.ofNat h.st.count)
    rcases List.mem_cons.mp hw with rfl | hw
    · show ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "free").toBitVec
      rw [z0]
      exact got_label hk hsm
    · obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      have ht := List.mem_range.mp ht
      have hx' := (by decide : ∀ p ∈ locM, p.1 < 24) x hx
      refine frame_in H hrs (.of (h.sums.2 x hx t ht) (congrArg BitVec.toNat (?_ : gh c vs (26 + 4 * x.1 + t) = _)))
      rw [show 26 + 4 * x.1 + t = 26 + (4 * x.1 + t) by omega]
      exact far _ (by omega)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := (by decide : ∀ p ∈ locR, p.1 < 24) y hy
    refine vec_four (n := 26 + 4 * y.1) (h.sums.1 y hy) fun t ht ↦ ?_
    show gh c vs (26 + 4 * y.1 + t) = _
    rw [show 26 + 4 * y.1 + t = 26 + (4 * y.1 + t) by omega]
    exact far _ (by omega)
  · have ec := hl.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 0) = true at ec
    rw [eq64] at ec
    have := congrArg BitVec.toNat (of_decide_eq_true ec)
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ c.T = 0; omega)
  -- The words in the frame at the call.
  let b : Nat → BitVec 64 := fun j ↦ if j < 96 then F j else (Sym.load 1 (32 + 8 * (j - 96)) 8).eval (upT.envAt k (gh c vs) m)
  have tab : ∀ x ∈ accE, x.1.eval (upT.envAt k (gh c vs) m) = den b x.2 := fun x hx ↦ by
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    have hj := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [den_one]
      exact (far j hj).trans (ite_eq_left hj).symm
    · rw [den_one]
      show _ = if 96 + j < 96 then _ else (Sym.load 1 (32 + 8 * (96 + j - 96)) 8).eval _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have words : ∀ p ∈ saved, ∀ t < 4, FW c st1.data (p.2 + 8 * t) (upW F (4 * p.1 + t)).toNat := fun p hp t ht ↦ by
    have h1 := leaf_terms hl.1 tab (List.all_eq_true.mp (List.all_eq_true.mp up_terms p hp) t (List.mem_range.mpr ht)) (show (upT.regions (gh c vs))[0]? = some (frameReg c.m0) by rw [hrs]; rfl)
    rw [H.slot, den_sumUp] at h1
    have hp' := (by decide : ∀ p ∈ saved, p.1 < 6) p hp
    have e : upW b (4 * p.1 + t) = upW F (4 * p.1 + t) := by
      have hb : ∀ j < 96, b j = F j := fun j hj ↦ ite_eq_left hj
      unfold upW
      rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    rwa [e] at h1
  have hdi : reg st1.data .rdi = q := hl.1.regs .rdi (.var 21) (by decide +kernel)
  have hret : retOf st1.data = Host.addrOf (k + 4484) := hl.2.2.2
  refine free_step (b := slotsOf c q) H hfr hSf k1 (.head _) hl.2.2.1 hdi r1 fun st2 σ2 k2 a2 ↦ ?_
  have hnd := List.nodup_cons.mp (own_nodup hk)
  have hown : (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)).filter (· ∉ [slotsOf c q]) = P.blocks c.a.n ++ pv.block 1 := by
    rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
    exact fun b hb ↦ decide_eq_true fun hx ↦ hnd.1 (List.mem_singleton.mp hx ▸ hb)
  rw [hown] at k2 a2
  have s2 : Stay c [] (P.blocks c.a.n ++ pv.block 1) st1.data st2.data := .after a2
  have s12 := (s1.sub fun _ h ↦ .tail _ h).trans s2 fun _ h ↦ h
  let vs2 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6)] ++ (List.range 24).map (upW F)
  have hrs2 : backT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  have far2 : ∀ j < 24, gh c vs2 (21 + j) = upW F j := fun j hj ↦ gh_far (hd := [_, _]) hj
  have q12 : reg st1.data .r12 = off P.tables (tableBytes * 6) := hl.1.regs .r12 (.var 20) (by decide +kernel)
  have q15 : reg st1.data .r15 = recOf P i := hl.1.regs .r15 (.var 19) (by decide +kernel)
  refine table_walk (A := backT) H k2 (s12.rbp.trans h.st.held.rounds.body.rbp) hp wBack hrs2 trivial trivial (a2.pc.trans hret) rfl ⟨(a2.regs .r15 rfl).trans q15, (a2.regs .r12 rfl).trans q12, trivial⟩
    (allOf_mk fun w hw ↦ ?_) trivial trivial (fun _ h ↦ by cases h) (bs := accB) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ k3 s3 ↦ .done _ (.inl ⟨hl3.2.2, σ2, ?_⟩)⟩, trivial⟩
  · obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have ht := List.mem_range.mp ht
    have hx' := (by decide : ∀ p ∈ saved, p.1 < 6 ∧ p.2 + 32 ≤ 3840) x hx
    refine frame_in H hrs2 (.of (s2.word (os := [x.2 + 8 * t]) ((by decide : ∀ x ∈ saved, ∀ t < 4, clearAll [] [x.2 + 8 * t] = true) x hx t ht) (.head _) (words x hx t ht)) (congrArg BitVec.toNat (?_ : gh c vs2 (21 + 4 * x.1 + t) = _)))
    rw [show 21 + 4 * x.1 + t = 21 + (4 * x.1 + t) by omega]
    exact far2 _ (by omega)
  have tab2 : ∀ x ∈ backE, x.1.eval (backT.envAt k (gh c vs2) st2.data) = den (upW F) x.2 := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [den_one]
    exact far2 j (List.mem_range.mp hj)
  have bt := back_terms
  rw [Bool.and_eq_true] at bt
  have s := s12.trans s3 fun _ h ↦ h
  refine ⟨h.st.held.touch he H (.of_stay s fun _ h ↦ h) k3 (h.st.held.keptC H) ?_, h.st.many, h.st.active, h.st.state, s.word (os := [160]) (by decide) (by decide) h.st.len, hl3.1.regs .r12 (.var 20) (by decide +kernel), hl3.1.regs .r15 (.var 19) (by decide +kernel),
    fun p hp ↦ ?_, fun t ht ↦ ?_⟩
  · refine (h.st.held.table he).1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ s.blocks.same (bufs_mem ((h.st.held.table he).2.symm ▸ h.st.held.lt) hb) le_rfl
    obtain ⟨b, hb, hx⟩ := ((h.st.held.rec_seen H).2 q hq).2
    exact s.blocks b hb q hx
  · have := vec_leaf hl3.1 tab2 (List.all_eq_true.mp bt.1 p hp)
    simpa only [den_one] using this
  · have h1 := leaf_terms hl3.1 tab2 (List.all_eq_true.mp bt.2 t (List.mem_range.mpr ht)) (show (backT.regions (gh c vs2))[0]? = some (frameReg c.m0) by rw [hrs2]; rfl)
    rwa [H.slot, den_one] at h1

end

#guard_axioms free_slots

end ProverAsm.Bus.X64.Table.Prove.Bind
