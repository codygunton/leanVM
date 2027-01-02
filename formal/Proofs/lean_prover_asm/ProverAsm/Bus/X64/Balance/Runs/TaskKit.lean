module

public import ProverAsm.Bus.X64.Balance.Runs.TaskTmpl
public import ProverAsm.Bus.X64.Balance.Runs.TaskCalls
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# Walks from a state of `leaf::prove_balance`, each with its own ghosts

- `here_mk`: a template at a state, from its registers and words. `itG`: ghosts of which those from `30` on are words of the frame.
- `tk_walk`: the walk from a template of the frame, each leaf as its check says. `still_leaf`, `calls_leaf`: what the cut keeps there.
- `slot_walk`: the same for a template with one more region, 24 bytes of a held block.
- `TasksItAt.move`: the tasks' iterator in another memory, at another place.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)

public section

/-! ## Bytes -/

section
variable {d d' : DataMem} {a a' : BitVec 64} {n : Nat}

/-- **The `n` bytes from `a'` in `d'` are those from `a` in `d`.** -/
@[expose] def Moved (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Moved.sub (h : Moved d d' a a' n) {o k : Nat} (hk : o + k ≤ n) : Moved d d' (off a o) (off a' o) k := fun i hi ↦ by
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Moved.bytes (h : Moved d d' a a' n) {bs : List UInt8} (hl : bs.length ≤ n) (hb : BytesAt d a bs) : BytesAt d' a' bs := fun i hi ↦ (h i (by omega)).trans (hb i hi)

theorem Moved.usize (h : Moved d d' a a' 8) {v : Nat} (hv : UsizeAt d a v) : UsizeAt d' a' v :=
  ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_of_digits hv.1 fun i hi ↦ (h i hi).trans ((ProverAsm.Bus.X64.wordAt_of_usizeAt hv).byte hi)) hv.1

theorem Moved.zero (h : Moved d d' a a' n) {k : Nat} (hk : k ≤ n) : Moved d d' a a' k := fun i hi ↦ h i (by omega)

theorem Eqs.moved (h : Eqs d d' a n) : Moved d d' a a n := h

/-- Bytes that a call copied. -/
theorem moved_bytesOf (h : BytesAt d' a' (NativeRustcX64.bytesOf d a n)) (hm : Mapped d a n) : Moved d d' a a' n := fun i hi ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [h i (by simpa [NativeRustcX64.bytesOf] using hi), hv]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hv, Option.getD_some]

/-- Bytes moved word by word. -/
theorem moved_words (h : ∀ j, 8 * j < n → ∃ v, WordAt d (off a (8 * j)) 8 v ∧ WordAt d' (off a' (8 * j)) 8 v) : Moved d d' a a' n := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := h (i / 8) (by omega)
  have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 i = off x (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := fun x ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega]
  rw [e, e, h2.byte (Nat.mod_lt _ (by decide)), h1.byte (Nat.mod_lt _ (by decide))]

/-- **The tasks' iterator moved.** -/
theorem TasksItAt.move {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {it : TasksIt} (h : TasksItAt d a shs gs it) (hm : Moved d d' a a' 152) (hs : Eqs d d' it.sp (16 * shs.length)) (hg : Eqs d d' it.gp (24 * gs.length)) :
    TasksItAt d' a' shs gs it := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have us : ∀ {o v : Nat}, o + 8 ≤ 152 → UsizeAt d (off a o) v → UsizeAt d' (off a' o) v := fun ho hv ↦ (hm.sub ho).usize hv
  have by1 : ∀ {o : Nat} {x : UInt8}, o + 1 ≤ 152 → BytesAt d (off a o) [x] → BytesAt d' (off a' o) [x] := fun ho hv ↦ (hm.sub ho).bytes (Nat.le_refl _) hv
  refine ⟨(hm.zero (by decide)).usize h1, us (by decide) h2, us (by decide) h3, us (by decide) h4, us (by decide) h5, h6, ?_, by1 (by decide) h8, h9, h10, h11, h12,
    fun i hi ↦ (hs.sub (by omega)).usize (h13 i hi), fun i hi ↦ (hg.sub (by omega)).usize (h14 i hi)⟩
  revert h7
  split
  · exact by1 (by decide)
  · rintro ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    exact ⟨us (by decide) k1, us (by decide) k2, us (by decide) k3, us (by decide) k4, us (by decide) k5, k6, k7, k8.imp (by1 (by decide)) (by1 (by decide))⟩

/-- The low byte of a word. -/
theorem low_of_byte {v : Nat} {x : UInt8} (h : WordAt d a 8 v) (hb : BytesAt d a [x]) : v % 256 = x.toNat := by
  have h1 := h.byte (i := 0) (by decide)
  have h2 := hb 0 (by simp)
  rw [h1] at h2
  have h3 := congrArg UInt8.toNat (Option.some.inj h2)
  simpa using h3

/-- The steps that the front iterator has left. -/
@[expose] def steps0 (it : TasksIt) : Nat := match it.front with
  | none => 0
  | some (_, _, _, k) => k

theorem steps0_le (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (it : TasksIt) : steps0 it ≤ (it.rest shs gs).length := by
  unfold steps0 TasksIt.rest
  split
  · exact Nat.zero_le _
  · rename_i h
    rw [h, List.length_append]
    simp

/-- **The words of the iterator that the size of a buffer comes from.** -/
theorem it_words {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {it : TasksIt} (h : TasksItAt d a shs gs it) {w : Nat → Nat} (hw : ∀ j < 19, WordAt d (off a (8 * j)) 8 (w j)) :
    w 18 % 256 = 2 ∧ (w 12 % 256 = 2 → steps0 it = 0) ∧ (w 12 % 256 ≠ 2 → w 10 = steps0 it) := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := h
  refine ⟨low_of_byte (hw 18 (by decide)) h8, ?_⟩
  unfold steps0
  rcases hf : it.front with _ | ⟨g, rows, z, k⟩
  · rw [hf] at h7
    exact ⟨fun _ ↦ rfl, fun hx ↦ absurd (low_of_byte (hw 12 (by decide)) h7) hx⟩
  · rw [hf] at h7
    obtain ⟨-, -, -, k4, -, -, -, k8⟩ := h7
    refine ⟨fun hx ↦ ?_, fun _ ↦ (hw 10 (by decide)).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt k4).2⟩
    rcases k8 with k8 | k8
    · rw [low_of_byte (hw 12 (by decide)) k8] at hx
      exact absurd hx (by decide)
    · rw [low_of_byte (hw 12 (by decide)) k8] at hx
      exact absurd hx (by decide)

end

/-! ## Words of the frame -/

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData}

/-- The frame is data memory. -/
theorem Body.fmap {δ : Nat} (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2464 ≤ c.S) : Mapped m.dmem (ProverAsm.Whir.Open.frameReg c.m0 2456 64).1 (ProverAsm.Whir.Open.frameReg c.m0 2456 64).2 :=
  ProverAsm.Whir.Open.frameReg_map hE.home hE.args hb.call hS

/-- **Each word of the frame has a value.** -/
theorem Body.word {δ : Nat} (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2464 ≤ c.S) {o : Nat} (ho : o + 8 ≤ 2528) : WordAt m.dmem (bf c.m0 o) 8 (wordOf m.dmem (bf c.m0 o) 8) := by
  refine ⟨fun i hi ↦ ?_, rfl⟩
  have h := hb.fmap hE hS (o + 8 + i) (by show o + 8 + i < 2456 + 16 + 64; omega)
  rw [show o + 8 + i = (o + i) + 8 by omega, ProverAsm.Whir.Open.frame_slot] at h
  have e : bf c.m0 o + BitVec.ofNat 64 i = slot c.m0 2456 (o + i) := by
    show slot c.m0 2456 o + _ = _
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  exact h

end

/-- **Ghosts**: `17` the frame's start, `18 + i` entry `i` of `vs`, and `30 + j` the word `j` from `a` in the frame. -/
@[expose] def itG (m0 : MachineData) (d : DataMem) (a : Nat) (vs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if i = 17 then rspOf m0 - BitVec.ofNat 64 (2456 + 8) else if 30 ≤ i then BitVec.ofNat 64 (wordOf d (bf m0 (a + 8 * (i - 30))) 8) else vs.getD (i - 18) 0

theorem itG_word {m0 : MachineData} {d : DataMem} {a : Nat} {vs : List (BitVec 64)} {j : Nat} : (itG m0 d a vs (30 + j)).toNat = wordOf d (bf m0 (a + 8 * j)) 8 := by
  have h : wordOf d (bf m0 (a + 8 * j)) 8 < 2 ^ 64 := wordOf_lt_pow _ _ 8
  unfold itG
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable [Host] {k : Nat} {c : Call} {A : Cut2} {g : Nat → BitVec 64} {s0 st st2 : MachineState} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

theorem frP_eval {n : Nat} (oA : OneRegion A 2456 n) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) {d : MachineData} (o : Nat) : (frP o).eval (A.envAt k g d) = bf c.m0 o := ptr_slot oA hg o

/-- **A template at a state.** -/
theorem here_mk {regs : List (Reg64 × Sym)} (oA : OneRegion A 2456 64) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + A.i))
    (hr : A.regs = (.rsp, .ptr 0 8) :: regs) (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ A.words, WordAt st.data.dmem (bf c.m0 (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat) : Here k c g A st := by
  refine ⟨hpc, fun p hp ↦ ?_, hw⟩
  rw [hr] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · refine hb.call.rsp.trans ((ptr_slot oA hg 0).trans ?_).symm
    simp [slot]
  · exact hregs p hp

theorem retOk_of {lf : Leaf} {d : MachineData} (h : stopOk A lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold stopOk at h
  split at h
  · rename_i hs
    rw [hs]
    trivial
  · rename_i hs
    rw [hs, beq_iff_eq.mp h]
    rfl
  · cases h

/-- **The walk from a template of the frame**, each leaf as its check says. -/
theorem tk_walk {p : Leaf → Bool} (hok : tkOk A p = true) (oA : OneRegion A 2456 64) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hH : Here k c g A st) (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data)
    (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ lf st2, p lf = true → lf.Holds (A.envAt k g st.data) k st2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  obtain ⟨lv, hw, hlv⟩ := tkOk_run hok
  exact hH.walk hE hb hS hp hw oA hg (allOf_of_forall fun lf hlf ↦ retOk_of (hlv lf hlf).1) hs (allOf_of_forall fun lf hlf st2 hl hs2 ↦ cont lf st2 (hlv lf hlf).2 hl hs2)

theorem regIs_eval {lf : Leaf} {r : Reg64} {v : Sym} (hl : lf.Holds (A.envAt k g st.data) k st2) (h : regIs lf r v = true) : reg st2.data r = v.eval (A.envAt k g st.data) := leaf_reg hl (beq_iff_eq.mp h)

theorem regs_same {lf : Leaf} {rs : List Reg64} (hl : lf.Holds (A.envAt k g st.data) k st2) (h : (rs.all fun r ↦ regIs lf r (.reg r)) = true) : ∀ r ∈ rs, reg st2.data r = reg st.data r := fun r hr ↦
  regIs_eval hl (List.all_eq_true.mp h r hr)

theorem at_pc {lf : Leaf} {i : Nat} (hl : lf.Holds (A.envAt k g st.data) k st2) (h : lf.stop = .at i) : st2.pc = Host.addrOf (k + i) := by
  have := hl.2.2
  rw [h] at this
  exact this

theorem call_pc {lf : Leaf} {l : Label} {i : Nat} (hl : lf.Holds (A.envAt k g st.data) k st2) (h : lf.stop = .call l i) : st2.pc = Kraken.label! l ∧ retOf st2.data = Host.addrOf (k + i) := by
  have := hl.2.2
  rw [h] at this
  exact this

/-- **A leaf in the body** of such a walk. -/
theorem still_leaf {lf : Leaf} {lim : List (Nat × Nat × Nat)} {rs : List Reg64} (oA : OneRegion A 2456 64) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S)
    (hl : lf.Holds (A.envAt k g st.data) k st2) (h : still lim rs lf = true) (hlim : frameLim 2456 lim = true) :
    Body c σ' lines own 0 st2.data ∧ Stay c (frOf lim) ((balancePs c.m0, 288) :: own) st.data st2.data ∧ ∀ r ∈ rs, reg st2.data r = reg st.data r := by
  simp only [still, Bool.and_eq_true] at h
  obtain ⟨b1, b2, b3⟩ := hb.leaf hE hS oA hg hl (o := 8) (δ := 0) (beq_iff_eq.mp h.1.1) rfl h.1.2 hlim
  exact ⟨b1, ⟨b2, hb.same_off hE b3⟩, regs_same hl h.2⟩

/-- **A leaf that calls `l`.** -/
theorem calls_leaf {lf : Leaf} {l : Label} {i : Nat} {lim : List (Nat × Nat × Nat)} {rs : List Reg64} (oA : OneRegion A 2456 64) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hE : AtEntry c)
    (hb : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S) (hl : lf.Holds (A.envAt k g st.data) k st2) (h : calls l i lim rs lf = true) (hlim : frameLim 2456 lim = true) :
    st2.pc = Kraken.label! l ∧ retOf st2.data = Host.addrOf (k + i) ∧ Body c σ' lines own 8 st2.data ∧ Stay c (frOf lim) ((balancePs c.m0, 288) :: own) st.data st2.data ∧ ∀ r ∈ rs, reg st2.data r = reg st.data r := by
  simp only [calls, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨b1, b2, b3⟩ := hb.leaf hE hS oA hg hl (o := 0) (δ := 8) (beq_iff_eq.mp h2) rfl h3 hlim
  obtain ⟨p1, p2⟩ := call_pc hl (beq_iff_eq.mp h1)
  exact ⟨p1, p2, b1, ⟨b2, hb.same_off hE b3⟩, regs_same hl h4⟩

/-! ## A walk that writes 24 bytes of a held block too -/

/-- The template's regions are the frame and 24 bytes at the ghost `18`. -/
structure SlotRegion (A : Cut2) : Prop where
  rs : A.rs = [(17, 2536), (18, 24)]
  vregs : A.vregs = []
  bounds : A.bounds = []
  labels : A.labels = []
  words : ∀ w ∈ A.words, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off

/-- **A walk over the frame and 24 bytes of a held block**, element `i` of `b`. -/
theorem slot_walk {p : Leaf → Bool} {regs : List (Reg64 × Sym)} {b : BitVec 64 × Nat} {i : Nat} (hok : tkOk A p = true) (oA : SlotRegion A) (hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) (hE : AtEntry c)
    (hb : Body c σ' lines own 0 st.data) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hs : Reaches s0 st) (hm : b ∈ own) (hi : 24 * i + 24 ≤ b.2) (hg1 : g 18 = off b.1 (24 * i)) (hpc : st.pc = Host.addrOf (k + A.i))
    (hr : A.regs = (.rsp, .ptr 0 8) :: regs) (hregs : ∀ p ∈ regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ A.words, WordAt st.data.dmem (bf c.m0 (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) {R : MachineState → Prop}
    (cont : ∀ lf st2, p lf = true → lf.Holds (A.envAt k g st.data) k st2 → Reaches s0 st2 →
      (∀ lim rs, still lim rs lf = true → (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 + 40 ≤ 2456) ∨ (q.1 = 1 ∧ q.2.2 ≤ 24)) → Body c σ' lines own 0 st2.data ∧ FrSame c.m0 2456 (2456 + 8 + 64) (frOf lim) st.data.dmem st2.data.dmem ∧
        (∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (off b.1 (24 * i)) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q) ∧ ∀ r ∈ rs, reg st2.data r = reg st.data r) →
      (∀ o v, hasWord A lf.S 0 (o + 8) v = true → WordAt st2.data.dmem (bf c.m0 o) 8 (v.eval (A.envAt k g st.data)).toNat) →
      (∀ o v, hasWord A lf.S 1 o v = true → WordAt st2.data.dmem (off (off b.1 (24 * i)) o) 8 (v.eval (A.envAt k g st.data)).toNat) → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  obtain ⟨lv, hrun, hlv⟩ := tkOk_run hok
  have hbs := (ProverAsm.Whir.Open.own_seen H hE.args hk hm (Nat.le_refl _) (ProverAsm.Whir.Open.own_live hk hm).2.2.2.2.1).part (o := 24 * i) (k := 24) hi (by decide)
  have hrs : A.regions g = ProverAsm.Whir.Open.frameReg c.m0 2456 64 :: [(off b.1 (24 * i), 24)] := by
    show A.rs.map _ = _
    rw [oA.rs]
    simp only [List.map_cons, List.map_nil, hg, hg1]
    rfl
  have hseen : ∀ r ∈ [(off b.1 (24 * i), 24)], ProverAsm.Whir.Open.Seen c.S c.m0 64 st.data.dmem r := fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hbs
  have hpw : [(off b.1 (24 * i), 24)].Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := List.pairwise_singleton _ _
  have h0 : (A.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  have h1 : (A.envAt k g st.data).base 1 = off b.1 (24 * i) := by
    show (((A.regions g)[1]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  have hfr : ∀ o, (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8) = bf c.m0 o := fun o ↦ by
    rw [h0]
    exact ProverAsm.Whir.Open.frame_slot (n := 64) o
  have hwf := ProverAsm.Whir.Open.tmpl_wf (k := k) H hE.args (F := 2456) hS (hb.fmap hE hS) hrs hseen hpw
  refine walk_step hp hrun hpc hwf (Cut2.match_of (fun p hp ↦ ?_) (fun w hw' j hj ↦ ?_) (fun p hp ↦ ?_) hal (fun p hp ↦ ?_) fun p hp ↦ ?_) (allOf_of_forall fun lf hlf ↦ retOk_of (hlv lf hlf).1) hs
    (allOf_of_forall fun lf hlf st2 hl hs2 ↦ cont lf st2 (hlv lf hlf).2 hl hs2 (fun lim rs h hlim ↦ ?_) (fun o v h ↦ ?_) fun o v h ↦ ?_)
  · rw [hr] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine hk.rsp.trans ?_
      show _ = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8
      rw [h0]
      generalize rspOf c.m0 = x
      bv_omega
    · exact hregs p hp
  · obtain ⟨r1, r2, r3⟩ := oA.words w hw'
    have := known_word (hw w hw') (i := j) (by omega)
    rw [← hfr, Nat.sub_add_cancel r3, BitVec.add_assoc, ← BitVec.ofNat_add, ← r1] at this
    exact this
  · rw [oA.labels] at hp; cases hp
  · rw [oA.vregs] at hp; cases hp
  · rw [oA.bounds] at hp; cases hp
  · simp only [still, Bool.and_eq_true] at h
    have hr1 : (A.regions g)[1]? = some (off b.1 (24 * i), 24) := by rw [hrs]; rfl
    have hsub : ∀ q, InRange (off b.1 (24 * i)) 24 q → InRegions own q := fun q hq ↦ by
      refine ⟨b, hm, ?_⟩
      have hw := (ProverAsm.Whir.Open.own_live hk hm).2.1
      have hw1 : NoWrap (off b.1 (24 * i)) 24 := hbs.noWrap
      have e : (off b.1 (24 * i)).toNat = b.1.toNat + 24 * i := toNat_add_ofNat _ _ (by unfold NoWrap at hw; omega)
      have := (NativeRustcX64.Sym.inRange_iff hw1).mp hq
      exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)
    obtain ⟨b1, b2, b3⟩ := ProverAsm.Whir.Open.tmpl_leaf (f' := 2456 + 0) H hE.args hk (by decide) hS hrs hseen hpw hl (o := 8) (beq_iff_eq.mp h.1.1) rfl h.1.2 fun q hq ↦ (hlim q hq).imp_right fun ⟨g1, g2⟩ ↦
      ⟨by omega, fun x n hx ↦ by rw [g1, hr1] at hx; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx); exact ⟨g2, fun q hq ↦ .inr (hsub q hq)⟩⟩
    refine ⟨⟨b1, holeKept_trans hb.hole fun q _ hn ↦ ?_⟩, b2, fun q hq hn ↦ b3 q hq fun x hx hne y n hy hin ↦ ?_, regs_same hl h.2⟩
    · have hst : ¬ scratchRet c.m0 c.S q := fun hq ↦ absurd hn (not_none_of_some (hk.stk_map H hq))
      rw [b3 q hst fun x hx hne y n hy hin ↦ ?_]
      · exact hn
      · rcases hlim x hx with g1 | ⟨g1, g2⟩
        · exact hne g1.1
        · rw [g1, hr1] at hy
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
          exact absurd hn (not_none_of_some (mapped_in hbs.map ((NativeRustcX64.Sym.inRange_iff hbs.noWrap).mpr (by simp only; omega))))
    · rcases hlim x hx with g1 | ⟨g1, g2⟩
      · exact hne g1.1
      · rw [g1, hr1] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
        exact hn ((NativeRustcX64.Sym.inRange_iff hbs.noWrap).mpr (by simp only; omega))
  · have := ProverAsm.Whir.Open.tmpl_word hrs hl h
    exact this
  · exact leaf_word hl.1 h (show (A.regions g)[1]? = some (off b.1 (24 * i), 24) by rw [hrs]; rfl)

end

end

end ProverAsm.Bus.X64.Balance.CutState
