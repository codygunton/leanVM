module

public import ProverAsm.Bus.X64.Table.Prove.Form.Push
public import ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Heavy

/-!
# A copy of columns

The code copies the columns of a linear form, word 0 of each of its records of 32 bytes, to the end of the list of the columns used.

- `Parts`: what the form has when its groups are built. `Copying`: `i` columns of `l` are copied.
- `copy_walk`: a walk that copies `K` more.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **The linear part, the edges' buffer and the groups**, with other blocks `tmp`. -/
structure Parts [Host] (X : Ctx) (tmp : List (BitVec 64 × Nat)) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  bld : Bld X σ' (tmp ++ grpBlocks v e gv rv) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  groups : GroupsAt X gv rv gs st.data

/-- The offsets that `Parts` reads. -/
def partOs : List Nat := [1408, 544, 96, 1536, 1544, 1152, 1160, 1168]

/-- **`i` columns of `l` are copied** from `s` to the end of `L0`, in the buffer `u`. -/
structure Copying [Host] (X : Ctx) (i : Nat) (u s : VecHdr) (L0 : List Nat) (l : Lin) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  parts : Parts X (u.block 8) σ' v e gv rv gs st
  sub : ∀ b ∈ s.block 32, b ∈ grpBlocks v e gv rv
  src : Buf st.data.dmem s 4 linR l
  room : L0.length + l.length ≤ u.cap.toNat
  buf : Buf st.data.dmem u 1 oneR (L0 ++ (l.take i).map (·.1))
  le : i ≤ l.length

/-- Word `w` of the first two words of each record of `l` from record `i` on. -/
def srcV (l : Lin) (i w : Nat) : BitVec 64 := linR (l.getD (i + w / 2) default) (w % 2)

/-- What is left for the loop after one of `k` at a time: 1 to `k`. -/
def tl (k n : Nat) : Nat := if n % k = 0 then k else n % k

end

public section

/-! ## Numbers -/

section
variable {a b n : Nat}

theorem mod32 {j : Nat} (hj : j ≤ 32) : BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 (2 ^ j - 1)) = BitVec.ofNat 64 (a % 2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ j - 1)))).toNat = _
  have h1 : 2 ^ j ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hj
  have h2 := Nat.mod_lt a (Nat.two_pow_pos j)
  have h3 := Nat.pow_dvd_pow 2 hj
  have h4 := Nat.pow_dvd_pow 2 (show j ≤ 64 by omega)
  have h0 := Nat.two_pow_pos j
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ j - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ j - 1 < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ h3, Nat.mod_mod_of_dvd _ h4, Nat.mod_mod_of_dvd _ h3, Nat.mod_mod_of_dvd _ h4,
    Nat.mod_eq_of_lt (show a % 2 ^ j < 2 ^ 64 by omega)]

theorem eq32 (hb : b < 2 ^ 32) : CmpOp.eq.apply .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 0) = decide (b = 0) := by
  show (BitVec.setWidth 32 _ == BitVec.setWidth 32 _) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (BitVec.ofNat 64 0).toNat = 0 from rfl]
  omega

theorem ult32 (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : CmpOp.ult.apply .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  show (BitVec.setWidth 32 _).ult (BitVec.setWidth 32 _) = _
  rw [BitVec.ult_eq_decide, decide_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem tail_eval [Kraken.Labels] {env : Env} {x : Sym} (hx : x.eval env = BitVec.ofNat 64 n) {j : Nat} (hj : j ≤ 30) :
    (Sym.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit (2 ^ j - 1))) (.lit 0)) (.lit (2 ^ j)) (.bin .and .W32 (.un .trunc .W32 x) (.lit (2 ^ j - 1)))).eval env = BitVec.ofNat 64 (tl (2 ^ j) n) := by
  have h1 : 2 ^ j ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hj
  have h2 := Nat.mod_lt n (Nat.two_pow_pos j)
  show (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (x.eval env)) (BitVec.ofNat 64 (2 ^ j - 1))) (BitVec.ofNat 64 0) = true then BitVec.ofNat 64 (2 ^ j) else BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (x.eval env)) (BitVec.ofNat 64 (2 ^ j - 1))) = _
  rw [hx, mod32 (by omega), eq32 (by omega)]
  unfold tl
  by_cases h : n % 2 ^ j = 0
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

/-- The code's `(a - b) % 4`. -/
theorem left4 (h : b ≤ a) : BinOp.and.apply .W32 (BinOp.sub.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 ((a - b) % 4) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a))) - BitVec.setWidth 32 (BitVec.ofNat 64 b))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 3))).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_sub]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl8 (h : a < 4) : BinOp.shl.apply .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * a) := by interval_cases a <;> decide

theorem tl_le {k : Nat} (hk : 0 < k) (h : 0 < n) : 0 < tl k n ∧ tl k n ≤ k ∧ tl k n ≤ n ∧ (n - tl k n) % k = 0 := by
  unfold tl
  have h1 := Nat.mod_lt n hk
  split
  · next h2 =>
    have h3 := Nat.le_of_dvd h (Nat.dvd_of_mod_eq_zero h2)
    exact ⟨hk, le_rfl, h3, by rw [Nat.sub_mod_eq_zero_of_mod_eq (by rw [h2, Nat.mod_self])]⟩
  · exact ⟨by omega, h1.le, Nat.mod_le _ _, Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod])⟩

end

section
variable {α : Type} [Inhabited α] {d d' : DataMem} {v : VecHdr} {l xs : List Nat}

/-- **More numbers**, written after the others. -/
theorem Buf.more (h : Buf d v 1 oneR l) (hlt : l.length + xs.length ≤ v.cap.toNat) (hs : ∀ i < 8 * v.cap.toNat, (i < 8 * l.length ∨ 8 * l.length + 8 * xs.length ≤ i) → d'.get? (off v.ptr i) = d.get? (off v.ptr i))
    (hn : ∀ j (hj : j < xs.length), ProverAsm.Runtime.WordAt d' (off (off v.ptr (8 * l.length)) (8 * j)) 8 (BitVec.ofNat 64 xs[j]).toNat) : Buf d' v 1 oneR (l ++ xs) := by
  refine ⟨by rw [List.length_append]; exact hlt, h.size, h.ne, h.al, h.ws.put (N := 8 * v.cap.toNat) (t := l.length) (K := xs.length) (by omega) hs (fun j hj ↦ ?_) (fun w hw _ ↦ recW_append hw) fun w hw ↦ by rw [List.length_append] at hw; omega⟩
  have e := recW_at (K := 1) (r := oneR) (l := l ++ xs) (i := l.length + j) (j := 0) (by rw [List.length_append]; omega) (by decide)
  rw [show 1 * (l.length + j) + 0 = l.length + j by omega, List.getElem_append_right (by omega)] at e
  rw [e]
  simp only [Nat.add_sub_cancel_left]
  exact at_place (hn j hj) (by omega)

end

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {u s v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {tmp tmp' bs : List (BitVec 64 × Nat)} {i K : Nat} {L : List (Nat × Nat)} {L0 : List Nat} {l : Lin}

/-- **The parts across a step** that leaves their blocks. -/
theorem Parts.step (G : Good X) (g : Parts X tmp σ' v e gv rv gs st) (s : Stay X.c L bs st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ'' X.lines (tmp' ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st'.data)
    (hb : ∀ b ∈ grpBlocks v e gv rv ++ X.rest, b ∈ bs) (hr : Reaches X.s0 st') (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L partOs = true := by decide +kernel) : Parts X tmp' σ'' v e gv rv gs st' := by
  have w := fun {o u : Nat} (ho : o ∈ partOs) (h : FW X.c st.data o u) ↦ s.word h2 ho h
  exact ⟨g.bld.step G s hk (fun b h ↦ hb b (List.mem_append_right _ h)) hr h1, g.lin.stay s (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_left _ h))) (clear_sub h2 rfl), ⟨w (by decide) g.hdr.1, w (by decide) g.hdr.2⟩,
    g.groups.stay s (fun b h ↦ hb b (List.mem_append_left _ (by simp only [grpBlocks, List.mem_append] at h ⊢; tauto))) (clear_sub h2 rfl)⟩

theorem parts_sub : ∀ b ∈ grpBlocks v e gv rv ++ X.rest, b ∈ tmp ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by
  simp only [Ctx.rest, List.mem_append] at h ⊢
  tauto

/-- A block of `tmp` is none of the others. -/
theorem not_parts {m : MachineData} {f : Nat} (hk : KeptC X.c f σ' X.lines (tmp ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) m) {b : BitVec 64 × Nat} (hb : b ∈ tmp) : b ∉ grpBlocks v e gv rv ++ X.rest := fun h ↦ by
  have hn := own_nodup hk
  rw [List.append_assoc, List.append_assoc] at hn
  exact (List.nodup_append.mp hn).2.2 b hb b h rfl

theorem Parts.quiet (G : Good X) (g : Parts X tmp σ' v e gv rv gs st) (s : Stay X.c L (X.own (tmp ++ grpBlocks v e gv rv)) st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ' X.lines (X.own (tmp ++ grpBlocks v e gv rv)) st'.data) (hr : Reaches X.s0 st')
    (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L partOs = true := by decide +kernel) : Parts X tmp σ' v e gv rv gs st' := g.step G s hk parts_sub hr h1 h2

/-- **A step that writes the frame alone.** -/
theorem Copying.quiet (G : Good X) (C : Copying X i u s L0 l σ' v e gv rv gs st) (s1 : Stay X.c L (X.own (u.block 8 ++ grpBlocks v e gv rv)) st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ' X.lines (X.own (u.block 8 ++ grpBlocks v e gv rv)) st'.data)
    (hr : Reaches X.s0 st') (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L partOs = true := by decide +kernel) : Copying X i u s L0 l σ' v e gv rv gs st' :=
  ⟨C.parts.quiet G s1 hk hr h1 h2, C.sub, C.src.same fun b h ↦ s1.blocks.same (parts_sub b (List.mem_append_left _ (C.sub b h))) le_rfl, C.room,
    C.buf.same fun b h ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl, C.le⟩

/-- The value of the ghosts from 40 on. -/
theorem src_ghost {pre : List (BitVec 64)} (hp : pre.length = 21) {n : Nat} {f : Nat → BitVec 64} {w : Nat} (hw : w < n) : gh X.c (pre ++ (List.range n).map f) (40 + w) = f w := by
  show (if 40 + w = 17 then _ else (_ :: (pre ++ (List.range n).map f)).getD (40 + w - 18) 0) = _
  rw [ite_eq_right (by omega), show 40 + w - 18 = (21 + w) + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hp, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hw]
  rfl

theorem srcV_zero {l : Lin} {i j : Nat} (h : i + j < l.length) : srcV l i (2 * j) = BitVec.ofNat 64 l[i + j].1 := by
  unfold srcV
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **A walk that copies `K` columns.** At each leaf the columns are there; its registers and conditions are left to the caller. -/
theorem copy_walk {R : MachineState → Prop} (G : Good X) (C : Copying X i u s L0 l σ' v e gv rv gs st) (hK : i + K ≤ l.length) (h0 : 0 < K) {A : Cut2} {pre : List (BitVec 64)} (hpre : pre.length = 21) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) = [frameReg X.c.m0, (off s.ptr (32 * i), 32 * K), (off u.ptr (8 * (L0.length + i)), 8 * K)])
    (hwd : A.words = srcW K) (hro : A.ro = [1]) (hlb : A.labels = []) (hvr : A.vregs = []) (hbd : A.bounds = []) (hpc : st.pc = Host.addrOf (X.k + A.i)) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data)) rg)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data) = (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (cont : AllOf (fun lf ↦ (WinAt lf.S 8 [] (2, 0, 8 * K) && wordsAt A lf.S 2 ((List.range K).map fun j ↦ (8 * j, .var (40 + 2 * j))) && (match lf.stop with | .at _ => true | _ => false)) = true ∧
      ∀ st1, lf.Holds (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data) X.k st1 → Copying X (i + K) u s L0 l σ' v e gv rv gs st1 ∧ Stay X.c [] (grpBlocks v e gv rv ++ X.rest) st.data st1.data → Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  have hk := C.parts.bld.kept G
  have hsl := C.src.le
  have hroom := C.room
  have sm : (s.ptr, 32 * s.cap.toNat) ∈ s.block 32 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have um : (u.ptr, 8 * u.cap.toNat) ∈ u.block 8 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have so : (s.ptr, 32 * s.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := parts_sub _ (List.mem_append_left _ (C.sub _ sm))
  have uo : (u.ptr, 8 * u.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ um))
  have hnu := not_parts hk um
  have hne : (s.ptr, 32 * s.cap.toNat) ≠ (u.ptr, 8 * u.cap.toNat) := fun h ↦ hnu (h ▸ List.mem_append_left _ (C.sub _ sm))
  have hap : Apart (off s.ptr (32 * i)) (32 * K) (off u.ptr (8 * (L0.length + i))) (8 * K) := apart_sub (own_apart hk so uo hne) (own_live hk so).2.1 (own_live hk uo).2.1 (by simp only; omega) (by simp only; omega) (by omega) (by omega)
  have hbase : (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data).base 1 = off s.ptr (32 * i) := by
    unfold Env.base
    rw [show (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data).regions = A.regions (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) from rfl, hrs]; rfl
  refine form_walk (A := A) (rs := [(off s.ptr (32 * i), 32 * K), (off u.ptr (8 * (L0.length + i)), 8 * K)]) (bs := []) G hk C.parts.bld.body.rbp hw hrs
    ⟨win_seen G hk so (by simp only; omega) (by omega), win_seen G hk uo (by simp only; omega) (by omega), trivial⟩ (by rw [hro]; exact ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩) hpc hA hregs (by
      rw [hwd]
      refine allOf_of_forall fun w hw ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      show ByteWord st.data.dmem ((A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data).base 1 + BitVec.ofNat 64 (32 * (j / 2) + 8 * (j % 2))) 8 (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i)) (40 + j))
      have hi : i + j / 2 < l.length := by omega
      have := C.src.ws.get (i := i + j / 2) (j := j % 2) hi (by omega)
      rw [hbase, src_ghost hpre hj, off_add, show 32 * i + (32 * (j / 2) + 8 * (j % 2)) = 8 * 4 * (i + j / 2) + 8 * (j % 2) by omega]
      refine .of this ?_
      unfold srcV
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl) (by rw [hlb]; trivial) hal (by rw [hvr]; exact fun _ h ↦ absurd h List.not_mem_nil) (by rw [hbd]; rfl) rfl
    (allOf_of_forall fun lf hm ↦ by
      have h := (mem_of_allOf cont hm).1
      rw [Bool.and_eq_true] at h
      have h := h.2
      cases he : lf.stop with
      | «at» _ => trivial
      | _ => rw [he] at h; cases h) C.parts.bld.reach
    (allOf_imp (fun lf hc ↦ ?_) lv cont)
  obtain ⟨ok, hc⟩ := hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  refine ⟨8, [], depth X.c.m0, by omega, .inr ⟨2, 0, 8 * K, (u.ptr, 8 * u.cap.toNat), 8 * (L0.length + i), 8 * K, ok.1.1, uo, by rw [hrs]; rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ hc st1 hl ?_⟩⟩
  have s2 := s1 _ parts_sub hnu
  have hw1 := leaf_words hl ok.1.2 (b := off u.ptr (8 * (L0.length + i))) (n := 8 * K) (by rw [hrs]; rfl)
  refine ⟨?_, s2⟩
  refine ⟨C.parts.step G s2 k1 (fun _ h ↦ h) hr1 rfl rfl, C.sub, C.src.same fun b h ↦ s2.blocks.same (List.mem_append_left _ (C.sub b h)) le_rfl, C.room, ?_, hK⟩
  have hl1 : (L0 ++ (l.take i).map (·.1)).length = L0.length + i := by rw [List.length_append, List.length_map, List.length_take, Nat.min_eq_left C.le]
  have hl2 : (((l.drop i).take K).map (·.1)).length = K := by rw [List.length_map, List.length_take, List.length_drop]; omega
  have e : L0 ++ (l.take (i + K)).map (·.1) = L0 ++ (l.take i).map (·.1) ++ ((l.drop i).take K).map (·.1) := by rw [List.take_add, List.map_append, List.append_assoc]
  rw [e]
  refine C.buf.more (by rw [hl1, hl2]; omega) (fun t ht hx ↦ q1 t ht (by rw [hl1, hl2] at hx; omega)) fun j hj ↦ ?_
  rw [hl2] at hj
  have := mem_of_allOf hw1 (a := (8 * j, .var (40 + 2 * j))) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  rw [hl1]
  have hv : (Sym.var (40 + 2 * j)).eval (A.envAt X.k (gh X.c (pre ++ (List.range (2 * K)).map (srcV l i))) st.data) = BitVec.ofNat 64 l[i + j].1 := (src_ghost hpre (show 2 * j < 2 * K by omega)).trans (srcV_zero (by omega))
  rw [hv] at this
  simpa only [List.getElem_map, List.getElem_take, List.getElem_drop] using this

#guard_axioms copy_walk

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
