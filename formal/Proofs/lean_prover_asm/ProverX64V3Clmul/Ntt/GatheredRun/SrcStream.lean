module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.CopyRun
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcOutWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamCopy
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: its two streamed copies

`stream_out` runs a copy from the end of its division to the end of the block (522). A row is `L` lines of 64 bytes, and
the `R` rows lie one after the other in the group. Line `k` of row `i` goes to the byte `8 (i I + 8 k)` of the window's
part at RDX. `Lines` and `Moved` are those of the copies of a lane-major message.

- `out_line`: one line. `out_lines`: the lines of a row. `out_row`: one row.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **At line `c`**, line `k` of its row, the row's end at the line `e`. `rv` has the registers that the loop does not
change. -/
structure LineO (d0 : DataMem) (dst : Nat → BitVec 64) (s : BitVec 64) (e c k : Nat) (rv : Reg64 → BitVec 64)
    (m : MachineData) : Prop where
  regs : ∀ r, [Reg64.rbx, .r9, .r11, .r14].contains r = false → reg m r = rv r
  r9 : reg m .r9 = s + BitVec.ofNat 64 (64 * c)
  r11 : reg m .r11 = BitVec.ofNat 64 k
  stop : rv .r8 = s + BitVec.ofNat 64 (64 * e)
  df : m.df = false
  mem : Moved d0 m.dmem dst s c

/-- Where line `c` of a group goes: line `c % L` of row `c / L`. -/
def rowDst (base : BitVec 64) (I L c : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (8 * (c / L * I)) + BitVec.ofNat 64 (8 * (c % L * 8))

/-- **At row `i` of `R`**: the lines left in RAX, a row's lines in RCX and its bytes in RSI, the window's part in RDX,
the rows' stride in words in RBX. -/
structure RowO (d0 : DataMem) (dst : Nat → BitVec 64) (s base b v12 : BitVec 64) (R L I i : Nat) (m : MachineData) :
    Prop where
  rsp : reg m .rsp = b + 8#64
  rax : reg m .rax = BitVec.ofNat 64 (L * (R - i))
  rcx : reg m .rcx = BitVec.ofNat 64 L
  rdx : reg m .rdx = base
  rsi : reg m .rsi = BitVec.ofNat 64 (64 * L)
  rdi : reg m .rdi = BitVec.ofNat 64 i
  r8 : reg m .r8 = s + BitVec.ofNat 64 (64 * (L * i))
  rbx : reg m .rbx = BitVec.ofNat 64 I
  r12 : reg m .r12 = v12
  df : m.df = false
  mem : Moved d0 m.dmem dst s (L * i)

/-- **After a streamed copy** of `R` rows of `L` lines, at the end of the block (522). -/
structure StreamedO [Host] (k : Nat) (d0 : DataMem) (dst : Nat → BitVec 64) (s b v12 : BitVec 64) (R L : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 522)
  rsp : reg st.data .rsp = b + 8#64
  r12 : reg st.data .r12 = v12
  df : st.data.df = false
  mem : Moved d0 st.data.dmem dst s (L * R)

end

public section

variable {d0 : DataMem} {dst : Nat → BitVec 64} {s pass base b v12 : BitVec 64} {n J R L I : Nat}
  {Off Rd Wr : BitVec 64 → Prop}

/-- The first line of row `i`, and the lines after it. -/
theorem rowDst_row (base : BitVec 64) (I i : Nat) {q : Nat} (hq : q < L) : rowDst base I L (L * i + q) =
    base + BitVec.ofNat 64 (8 * (i * I)) + BitVec.ofNat 64 (8 * (q * 8)) := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  unfold rowDst
  rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hq, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

/-- Six bits to the left are 64 times the number. -/
theorem shl6_apply (a : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 by decide]
  change BitVec.ofNat 64 a <<< 6 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [Host] {k : Nat}

/-- **One line**: 64 bytes to the window, then the next line or the row's end. -/
theorem out_line (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {head out : Nat} {S' : SState}
    (hw : run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO head sLine =
      some [⟨[(cLineO, true)], S', .at head⟩, ⟨[(cLineO, false)], S', .at out⟩]) (hS : lineOk S' = true)
    (L : Lines d0 dst s pass n J Off Rd Wr) (hal : ∀ c < n, (dst c).toNat % 32 = 0) {e c q : Nat}
    {rv : Reg64 → BitVec 64} {st : MachineState} (hc : c < e)
    (he : e ≤ n) (hpc : st.pc = Host.addrOf (k + head)) (hps : rv .r15 = pass)
    (hd : dst c = rv .r10 + BitVec.ofNat 64 (8 * (q * J))) (A : LineO d0 dst s e c q rv st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => LineO d0 dst s e (c + 1) (q + 1) rv s'.data ∧
      (c + 1 < e → s'.pc = Host.addrOf (k + head)) ∧ (c + 1 = e → s'.pc = Host.addrOf (k + out))) st := by
  simp only [lineOk, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨g9, g11⟩, g15⟩, gk⟩, gw⟩, gb⟩ := hS
  have g9 := of_decide_eq_true g9
  have g11 := of_decide_eq_true g11
  have g15 := of_decide_eq_true g15
  have hcn : c < n := by omega
  have hsn : s.toNat + 64 * n ≤ 2 ^ 64 := L.snw
  have hr10 : reg st.data .r10 = rv .r10 := A.regs .r10 rfl
  have hr15 : reg st.data .r15 = pass := (A.regs .r15 rfl).trans hps
  have hr8 : reg st.data .r8 = s + BitVec.ofNat 64 (64 * e) := (A.regs .r8 rfl).trans A.stop
  -- the group's line, in the group
  have hsrc : ∀ j < 64, InRange s (64 * n) (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have hsnw : NoWrap (s + BitVec.ofNat 64 (64 * c)) 64 := by
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hmap : ∀ {q : BitVec 64}, (d0.get? q).isSome → (st.data.dmem.get? q).isSome := fun h => A.mem.kept _ h
  have hsm : ∀ j < 64, (d0.get? (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j)).isSome := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact L.smap _ (by omega)
  have hwf : (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun j hj => hmap (L.dmap c hcn j hj), L.dnw c hcn⟩, ⟨fun j hj => hmap (hsm j hj), hsnw⟩,
      ⟨fun j hj => hmap (L.pmap j hj), L.pnw⟩, trivial⟩ fun r r' x x' m m' hr hne h1 h2 => ?_
    have h3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have h3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : r = 0 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd List.mem_cons_self hr
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl
    · cases h1
      cases h2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (L.apart c hcn _ hin).1 (hsrc j hj)
    · cases h1
      cases h2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (L.apart c hcn _ hin).2.1 (ProverAsm.Runtime.inRange_ofLt hj)
  have hJ : (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 2 184 8 = BitVec.ofNat 64 J :=
    ProverX64V3Clmul.Trace.eval_load (L.stride.of_agree fun i hi => A.mem.off L (Nat.le_of_lt hcn) (.inr (.inl (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)))))
  -- the line's address in the window
  have hline : lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = dst c := by
    show BinOp.apply .add .W64 (reg st.data .r10) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (reg st.data .r11)
      ((envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 2 184 8)) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hr10, A.r11, hJ, hd]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm (q * J) 8]
  have hm0 : Match (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) sLine st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
      ⟨ProverAsm.Witness.X64.Lanes.align_bound (r := 0) (k := 5) (by decide) (hal c hcn), trivial⟩ ⟨?_, ?_, trivial⟩
    · show reg st.data .r9 = s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 0
      rw [A.r9, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show reg st.data .r15 = pass + BitVec.ofInt 64 0
      rw [hr15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = dst c + BitVec.ofInt 64 0
      rw [hline, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data)) = dst c + BitVec.ofInt 64 32
      rw [ProverX64V3Clmul.Trace.add_apply, hline, BitVec.add_comm]
      rfl
  have h9 : s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 64 = s + BitVec.ofNat 64 (64 * (c + 1)) := by
    show s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 64 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  -- the test of the row's end
  have hcond : ∀ b, cLineO.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = b →
      (b = true ↔ c + 1 ≠ e) := fun b hb => by
    have e1 : cLineO.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) =
        !(low .W64 (s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 64) == low .W64 (reg st.data .r8)) := rfl
    rw [e1, low_W64, low_W64, h9, hr8] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      add_eq_iff (a := 64 * (c + 1)) (b := 64 * e) s (by omega) (by omega) (by omega) (by omega)]
    omega
  -- a leaf
  have fin : ∀ s' : MachineState, Match (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) S' s'.data →
      LineO d0 dst s e (c + 1) (q + 1) rv s'.data := fun s' hm => by
    refine ⟨fun r hr => ?_, (hm.regs .r9 _ g9).trans h9, ?_, A.stop, hm.df.trans A.df, A.mem.next L hcn ?_ ?_
      (hm.kept_ro hwf)⟩
    · by_cases h15 : r = .r15
      · subst h15
        refine (hm.regs .r15 _ g15).trans ?_
        show pass + BitVec.ofInt 64 0 = _
        rw [ProverX64V3Clmul.Trace.add_ofInt_zero, hps]
      · refine (hm.regs r _ (keepsRegs_get gk ?_)).trans (A.regs r hr)
        revert hr h15
        cases r <;> decide
    · refine (hm.regs .r11 _ g11).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r11) (BitVec.ofNat 64 1) = _
      rw [ProverX64V3Clmul.Trace.add_apply, A.r11, ← BitVec.ofNat_add]
    · intro j hj
      have h := hm.mem 0 (dst c) 64 rfl j hj
      unfold memByte at h
      rw [of_decide_eq_true (List.all_eq_true.mp gb j (List.mem_range.mpr hj))] at h
      have h2 : s'.data.dmem.get? (dst c + BitVec.ofNat 64 j) =
        some (Sym.byteOf ((envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 1 (8 * (j / 8)) 8)
          (j % 8)) := h
      rw [byteOf_load (by omega) (by decide), show 8 * (j / 8) + j % 8 = j by omega] at h2
      have h4 : s'.data.dmem.get? (dst c + BitVec.ofNat 64 j) =
        some ((st.data.dmem.get? (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j)).getD 0) := h2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap (hsm j hj))
      have h5 : st.data.dmem.get? (s + BitVec.ofNat 64 (64 * c + j)) = some v := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact hv
      exact h4.trans ((congrArg (fun o : Option UInt8 => some (o.getD 0)) hv).trans h5.symm)
    · intro p hp
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr b sz hb hin => hp ?_
      obtain rfl := List.mem_singleton.mp hr
      cases hb
      exact hin
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r b m hb i hi => ?_) (fun r b m hb hr i hi => ?_)
    hpc hm0 ⟨?_, ?_, trivial⟩
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (L.acc c hcn _ (ProverAsm.Runtime.inRange_ofLt hi)).1
    · cases hb
      exact L.read _ (.inl (hsrc i hi))
    · cases hb
      exact L.read _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))
    · simp [envL, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (L.acc c hcn _ (ProverAsm.Runtime.inRange_ofLt hi)).2
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · simp [envL, Env.ofMachine] at hb
  · rintro s' ⟨hm, hcs, hpc'⟩
    exact .done _ ⟨fin s' hm, fun _ => hpc', fun h => absurd h ((hcond _ hcs.1).mp rfl)⟩
  · rintro s' ⟨hm, hcs, hpc'⟩
    refine .done _ ⟨fin s' hm, fun h => ?_, fun _ => hpc'⟩
    exact absurd ((hcond _ hcs.1).mpr (Nat.ne_of_lt h)) Bool.false_ne_true

/-- **The lines of a row**, from its line `q`. -/
theorem out_lines (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {head out : Nat} {S' : SState}
    (hw : run ProverX64V3Clmul.Ntt.RunClosure0.code jtO cutsO head sLine =
      some [⟨[(cLineO, true)], S', .at head⟩, ⟨[(cLineO, false)], S', .at out⟩]) (hS : lineOk S' = true)
    (L : Lines d0 dst s pass n J Off Rd Wr) (hal : ∀ c < n, (dst c).toNat % 32 = 0) {a e : Nat}
    {rv : Reg64 → BitVec 64} (he : e ≤ n) (hps : rv .r15 = pass)
    (hd : ∀ q, a + q < e → dst (a + q) = rv .r10 + BitVec.ofNat 64 (8 * (q * J))) :
    ∀ (r q : Nat) (st : MachineState), a + q + (r + 1) = e → st.pc = Host.addrOf (k + head) →
      LineO d0 dst s e (a + q) q rv st.data → Eventually (step1Acc Rd Wr Host.exe) (fun s' =>
        s'.pc = Host.addrOf (k + out) ∧ LineO d0 dst s e e (e - a) rv s'.data) st
  | 0, q, st, hr, hpc, A => by
    refine (out_line hk hw hS L hal (by omega) he hpc hps (hd q (by omega)) A).monoR fun s' ⟨A', _, h⟩ =>
      ⟨h (by omega), ?_⟩
    rwa [show a + q + 1 = e by omega, show q + 1 = e - a by omega] at A'
  | r + 1, q, st, hr, hpc, A =>
    (out_line hk hw hS L hal (by omega) he hpc hps (hd q (by omega)) A).bindR fun s' ⟨A', h, _⟩ =>
      out_lines hk hw hS L hal he hps hd r (q + 1) s' (by omega) (h (by omega)) A'

/-! ## The rows -/

omit [Host] in
/-- The accesses of a walk that only reads the frame. -/
theorem envR_acc {d : MachineData} (hRd : ∀ q, InRange b 520 q → Rd q) :
    (∀ (r : Nat) (x : BitVec 64) (m : Nat), (envR b d).regions[r]? = some (x, m) → ∀ j < m,
      Rd (x + BitVec.ofNat 64 j)) ∧
    ∀ (r : Nat) (x : BitVec 64) (m : Nat), (envR b d).regions[r]? = some (x, m) → r ∉ (envR b d).roRegions →
      ∀ j < m, Wr (x + BitVec.ofNat 64 j) := by
  refine ⟨fun r x m hb j hj => ?_, fun r x m hb hr j hj => ?_⟩
  · rcases r with _ | r
    · cases hb
      exact hRd _ (ProverAsm.Runtime.inRange_ofLt hj)
    · simp [envR, Env.ofMachine] at hb
  · rcases r with _ | r
    · exact absurd List.mem_cons_self hr
    · simp [envR, Env.ofMachine] at hb

variable {c : StreamOut} {st : MachineState}

/-- **A row**, then the next one or the end of the block. -/
theorem out_row (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : StreamOutCode c)
    (E : Lines d0 (rowDst base I L) s pass (L * R) 8 (InRange b 520) Rd Wr)
    (hal : ∀ c < L * R, (rowDst base I L c).toNat % 32 = 0) (hbn : NoWrap b 520) (hbm : Mapped d0 b 520)
    (hp : WordAt d0 (b + BitVec.ofNat 64 32) 8 pass.toNat) (hL : 0 < L) {i : Nat} (hi : i < R)
    (hpc : st.pc = Host.addrOf (k + c.head)) (A : RowO d0 (rowDst base I L) s base b v12 R L I i st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => RowO d0 (rowDst base I L) s base b v12 R L I (i + 1) s'.data ∧
      (i + 1 < R → s'.pc = Host.addrOf (k + c.head)) ∧ (i + 1 = R → s'.pc = Host.addrOf (k + 522))) st := by
  obtain ⟨S1, hw1, gz1, hr1⟩ := C.row
  obtain ⟨S2, hw2, hS2⟩ := C.line
  obtain ⟨S3, hw3, gz3, hr3⟩ := C.tail
  simp only [streamRowRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr1
  simp only [streamEndRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := hr1
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hr3
  have hsn : s.toNat + 64 * (L * R) ≤ 2 ^ 64 := E.snw
  have q1 : L * (i + 1) = L * i + L := Nat.mul_succ L i
  have q2 : L * (i + 1) ≤ L * R := Nat.mul_le_mul_left L hi
  have hwf : (envR b st.data).WFRo := envR_wf (fun j hj => A.mem.kept _ (hbm j hj)) hbn
  obtain ⟨hR, hW⟩ := envR_acc (d := st.data) (Wr := Wr) fun q hq => E.read q (.inr (.inr hq))
  have hm0 : Match (envR b st.data) sRowB st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨A.rsp, trivial⟩ trivial trivial trivial
  have hps : (envR b st.data).load 0 32 8 = pass := by
    have h : WordAt st.data.dmem (b + BitVec.ofNat 64 32) 8 pass.toNat := hp.of_agree fun j hj =>
      A.mem.off E (by omega) (.inr (.inr (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact ProverAsm.Runtime.inRange_ofLt (by omega))))
    exact (envR_load h).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  refine walk_thenAcc hk hw1 hwf ⟨trivial, trivial⟩ hR hW hpc hm0 ⟨?_, trivial⟩
  rintro s1 ⟨hm, -, hpc1⟩
  have hm : Match (envR b st.data) S1 s1.data := hm
  have h10 : reg s1.data .r10 = base + BitVec.ofNat 64 (8 * (i * I)) := by
    refine (hm.regs .r10 _ g4).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (reg st.data .rdi) (reg st.data .rbx)) (BitVec.ofNat 64 8)) = _
    rw [A.rdx, A.rdi, A.rbx, row_eval]
  have h15 : reg s1.data .r15 = pass := (hm.regs .r15 _ g7).trans hps
  have hstop : reg s1.data .r8 = s + BitVec.ofNat 64 (64 * (L * (i + 1))) := by
    refine (hm.regs .r8 _ g3).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rsi) (reg st.data .r8) = _
    rw [ProverX64V3Clmul.Trace.add_apply, A.rsi, A.r8, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 64 * (L * i) + 64 * L = 64 * (L * (i + 1)) by omega]
  have hLn : LineO d0 (rowDst base I L) s (L * (i + 1)) (L * i + 0) 0 (reg s1.data) s1.data :=
    ⟨fun _ _ => rfl, (hm.regs .r9 _ g2).trans A.r8, hm.regs .r11 _ g6, hstop, hm.df.trans A.df,
      A.mem.congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gz1 fun r hr => absurd hr List.not_mem_nil⟩
  refine (out_lines hk hw2 hS2 E hal (a := L * i) (e := L * (i + 1)) q2 h15 (fun q hq => by
    rw [h10]
    exact rowDst_row base I i (by omega)) (L - 1) 0 s1 (by omega) hpc1 hLn).bindR fun s2 ⟨hpc2, L2⟩ => ?_
  have k2 : ∀ r, [Reg64.rbx, .r9, .r11, .r14].contains r = false → reg s2.data r = reg s1.data r := L2.regs
  have hax : reg s2.data .rax = BitVec.ofNat 64 (L * (R - i)) :=
    (k2 .rax rfl).trans ((hm.regs .rax _ g8).trans A.rax)
  have hcx : reg s2.data .rcx = BitVec.ofNat 64 L := (k2 .rcx rfl).trans ((hm.regs .rcx _ g9).trans A.rcx)
  have hleft : leftS.eval (envZ s2.data) = BitVec.ofNat 64 (L * (R - (i + 1))) := by
    show BinOp.apply .sub .W64 (reg s2.data .rax) (reg s2.data .rcx) = _
    rw [hax, hcx]
    exact sub_step hi
  have hcond : (cAtMostO (.reg .rcx) leftS).eval (envZ s2.data) = true ↔ i + 1 < R := by
    have e : (cAtMostO (.reg .rcx) leftS).eval (envZ s2.data) = ((low .W64 (reg s2.data .rcx)).ult
      (low .W64 (leftS.eval (envZ s2.data))) || low .W64 (reg s2.data .rcx) ==
        low .W64 (leftS.eval (envZ s2.data))) := rfl
    have hle : L * (R - (i + 1)) ≤ L * R := Nat.mul_le_mul_left L (Nat.sub_le _ _)
    have hL1 : L * 1 ≤ L * R := Nat.mul_le_mul_left L (by omega)
    rw [e, le_test (m := L) (n := R - (i + 1)) hL (by omega) (by omega) hcx hleft]
    omega
  have fin : ∀ s3 : MachineState, Match (envZ s2.data) S3 s3.data →
      RowO d0 (rowDst base I L) s base b v12 R L I (i + 1) s3.data := fun s3 hm3 => by
    refine ⟨(hm3.regs .rsp _ t1).trans ((k2 .rsp rfl).trans (hm.regs .rsp _ g1)), (hm3.regs .rax _ t2).trans hleft,
      (hm3.regs .rcx _ t6).trans hcx,
      (hm3.regs .rdx _ t7).trans ((k2 .rdx rfl).trans ((hm.regs .rdx _ g10).trans A.rdx)),
      (hm3.regs .rsi _ t8).trans ((k2 .rsi rfl).trans ((hm.regs .rsi _ g11).trans A.rsi)),
      (hm3.regs .rdi _ t3).trans ?_, (hm3.regs .r8 _ t5).trans ((k2 .r8 rfl).trans hstop),
      (hm3.regs .rbx _ t4).trans ((k2 .r13 rfl).trans ((hm.regs .r13 _ g5).trans A.rbx)),
      (hm3.regs .r12 _ t9).trans ((k2 .r12 rfl).trans ((hm.regs .r12 _ g13).trans A.r12)), hm3.df.trans L2.df,
      L2.mem.congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm3 (wfZ _) gz3 fun r hr =>
        absurd hr List.not_mem_nil⟩
    have hdi : reg s2.data .rdi = BitVec.ofNat 64 i := (k2 .rdi rfl).trans ((hm.regs .rdi _ g12).trans A.rdi)
    show BinOp.apply .add .W64 (reg s2.data .rdi) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hdi, ← BitVec.ofNat_add]
  refine walk_thenAcc hk hw3 (wfZ s2.data) ⟨trivial, trivial, trivial⟩ (fun r x m hb => ?_) (fun r x m hb => ?_) hpc2
    (matchZ s2.data) ⟨?_, ?_, trivial⟩
  · simp [envZ, Env.ofMachine] at hb
  · simp [envZ, Env.ofMachine] at hb
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have hlt := hcond.mp hcs.1
    exact .done _ ⟨fin s3 hm3, fun _ => hpc3, fun h => absurd hlt (by omega)⟩
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have hcs' : (cAtMostO (.reg .rcx) leftS).eval (envZ s2.data) = false := hcs.1
    exact .done _ ⟨fin s3 hm3, fun h => absurd (hcs'.symm.trans (hcond.mpr h)) Bool.false_ne_true, fun _ => hpc3⟩

/-- **All the rows**, from the row `i`. -/
theorem out_rows (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : StreamOutCode c)
    (E : Lines d0 (rowDst base I L) s pass (L * R) 8 (InRange b 520) Rd Wr)
    (hal : ∀ c < L * R, (rowDst base I L c).toNat % 32 = 0) (hbn : NoWrap b 520) (hbm : Mapped d0 b 520)
    (hp : WordAt d0 (b + BitVec.ofNat 64 32) 8 pass.toNat) (hL : 0 < L) :
    ∀ (r i : Nat) (st : MachineState), i + (r + 1) = R → st.pc = Host.addrOf (k + c.head) →
      RowO d0 (rowDst base I L) s base b v12 R L I i st.data →
      Eventually (step1Acc Rd Wr Host.exe) (StreamedO k d0 (rowDst base I L) s b v12 R L) st
  | 0, i, st, hr, hpc, A => (out_row hk C E hal hbn hbm hp hL (by omega) hpc A).monoR fun s' ⟨A', _, h⟩ =>
      ⟨h (by omega), A'.rsp, A'.r12, A'.df, by
        have hm := A'.mem
        rwa [show i + 1 = R by omega] at hm⟩
  | r + 1, i, st, hr, hpc, A => (out_row hk C E hal hbn hbm hp hL (by omega) hpc A).bindR fun s' ⟨A', h, _⟩ =>
      out_rows hk C E hal hbn hbm hp hL r (i + 1) s' (by omega) (h (by omega)) A'

/-- **A streamed copy**, from the end of its division: the group's `L * R` lines in RSI, the remainder 0 in RDX, a row's
lines in RCX, the word of the window in R14, the rows' stride in RBX. -/
theorem stream_out (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : StreamOutCode c)
    {w : BitVec 64} {p i0 : Nat} (hi0 : i0 ∈ [c.q64, c.q32])
    (E : Lines st.data.dmem (rowDst (w + BitVec.ofNat 64 (8 * p)) I L) s pass (L * R) 8 (InRange b 520) Rd Wr)
    (hal : ∀ c < L * R, (rowDst (w + BitVec.ofNat 64 (8 * p)) I L c).toNat % 32 = 0) (hbn : NoWrap b 520)
    (hbm : Mapped st.data.dmem b 520) (hp : WordAt st.data.dmem (b + BitVec.ofNat 64 32) 8 pass.toNat)
    (hw : WordAt st.data.dmem (b + BitVec.ofNat 64 24) 8 w.toNat)
    (hs : WordAt st.data.dmem (b + BitVec.ofNat 64 c.os) 8 s.toNat) (hL : 0 < L) (hR : 0 < R)
    (hpc : st.pc = Host.addrOf (k + i0)) (hsp : reg st.data .rsp = b + 8#64)
    (hsi : reg st.data .rsi = BitVec.ofNat 64 (L * R)) (hdx : reg st.data .rdx = 0#64)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 L) (h14 : reg st.data .r14 = BitVec.ofNat 64 p)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 I) (h12 : reg st.data .r12 = v12) (hdf : st.data.df = false) :
    Eventually (step1Acc Rd Wr Host.exe)
      (StreamedO k st.data.dmem (rowDst (w + BitVec.ofNat 64 (8 * p)) I L) s b v12 R L) st := by
  obtain ⟨S0, S1, hw1, gz, hr⟩ := C.way i0 hi0
  simp only [streamRegs, regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hr
  have hsn : s.toNat + 64 * (L * R) ≤ 2 ^ 64 := E.snw
  have hL1 : L * 1 ≤ L * R := Nat.mul_le_mul_left L hR
  have hwf : (envR b st.data).WFRo := envR_wf hbm hbn
  obtain ⟨hRd, hWr⟩ := envR_acc (d := st.data) (Wr := Wr) fun q hq => E.read q (.inr (.inr hq))
  have hm0 : Match (envR b st.data) sRowB st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hsp, trivial⟩ trivial trivial trivial
  have hleft : leftO.eval (envR b st.data) = BitVec.ofNat 64 (L * R) := by
    show BinOp.apply .sub .W64 (reg st.data .rsi) (reg st.data .rdx) = _
    rw [hsi, hdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.sub_zero _
  have hle := (le_test (m := L) (n := R) hL (by omega) (by omega) hcx hleft).mpr hR
  refine walk_thenAcc hk hw1 hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc hm0 ⟨?_, ?_, trivial⟩
  · -- the group has a row
    rintro s' ⟨-, hcs, -⟩
    exfalso
    have h : ((!((low .W64 (reg st.data .rcx)).ult (low .W64 (leftO.eval (envR b st.data))))) &&
      (!(low .W64 (reg st.data .rcx) == low .W64 (leftO.eval (envR b st.data))))) = true := hcs.1
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h
    rw [h.1, h.2] at hle
    exact Bool.false_ne_true hle
  · rintro s1 ⟨hm, -, hpc1⟩
    have hm : Match (envR b st.data) S1 s1.data := hm
    refine out_rows hk C E hal hbn hbm hp hL (R - 1) 0 s1 (by omega) hpc1 ⟨hm.regs .rsp _ g1,
      (hm.regs .rax _ g2).trans hleft, (hm.regs .rcx _ g3).trans hcx, (hm.regs .rdx _ g4).trans ?_,
      (hm.regs .rsi _ g5).trans ?_, hm.regs .rdi _ g6, (hm.regs .r8 _ g7).trans ?_, (hm.regs .rbx _ g8).trans hbx,
      (hm.regs .r12 _ g9).trans h12, hm.df.trans hdf, ?_⟩
    · show BinOp.apply .add .W64 ((envR b st.data).load 0 24 8) (BinOp.apply .mul .W64 (reg st.data .r14)
        (BitVec.ofNat 64 8)) = _
      rw [ProverX64V3Clmul.Trace.add_apply, envR_load hw, ProverX64V3Clmul.Trace.ofNat_toNat', h14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · show BinOp.apply .shl .W64 (reg st.data .rcx) (BitVec.ofNat 64 6) = _
      rw [hcx]
      exact shl6_apply L
    · rw [Nat.mul_zero, Nat.mul_zero]
      exact ((envR_load hs).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)).trans (BitVec.add_zero s).symm
    · rw [Nat.mul_zero]
      exact (Moved.zero _ _ _).congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gz fun r hr =>
        absurd hr List.not_mem_nil

end

end

#guard_axioms stream_out

end ProverX64V3Clmul.Ntt.GatheredRun
