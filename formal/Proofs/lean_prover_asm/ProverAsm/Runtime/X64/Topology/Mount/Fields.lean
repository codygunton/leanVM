module

public import ProverAsm.Runtime.X64.Topology.Mount.End
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: the first fields of a line

The text `T` is a trimmed line, at `q` in the line's buffer. From `343` the code looks for the first five spaces, one
after the other: `at428`, `at466`, `at509` and `at551`, each with `memchr_aligned` for 16 bytes and more, else byte by
byte. The fifth part is the mount point; the split of the rest, on the frame at `8`, is then ready for `next_back`
(`Sp`), at its call returning to `594`.

At a space the code compares the byte again and checks bounds; those branches are dead (`dead_byte`, `dead_ge`,
`dead_gt`).
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The words of the split at `8` in the frame, 72 bytes: from `a` to `e` are left of the `n` bytes at `q`. The fifth is
`a` again, once set; the last three hold its small fields. -/
abbrev spw (q : BitVec 64) (n a e : Nat) (y x g h : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, BitVec.ofNat 64 a), (16, BitVec.ofNat 64 e), (24, q), (32, BitVec.ofNat 64 n), (40, y),
    (48, BitVec.ofNat 64 e), (56, x), (64, g), (72, h)]

/-- The small fields: the separator is a space, one byte long, a last empty part counts, and the split goes on. -/
structure Small (x g h : BitVec 64) : Prop where
  x : x.toNat % 256 = 32
  g : g.toNat % 256 = 1
  h : h.toNat % 65536 = 1

/-- **Where the search for the fields starts**: the text's address in R11, its length in R12. -/
abbrev rg0 (w : W) (T : List UInt8) : List (Reg64 × BitVec 64) :=
  [(.rbx, BitVec.ofNat 64 (w.P + w.C.length)), (.r12, BitVec.ofNat 64 T.length)]

/-- The words of the frame while the fields are searched. -/
abbrev exF (w : W) (q : BitVec 64) (n a : Nat) (y x g h : BitVec 64) : List (Nat × BitVec 64) :=
  spw q n a n y x g h ++ [(576, BitVec.ofNat 64 w.P)]

/-- The words behind the third space. -/
abbrev exG (w : W) (q : BitVec 64) (n s2 : Nat) (y x g h : BitVec 64) : List (Nat × BitVec 64) :=
  (536, BitVec.ofNat 64 (s2 + 1)) :: exF w q n 0 y x g h

/-- The words at the first call of `next_back`: the split of what is behind the mount point. -/
abbrev exS (w : W) (s2 s3 : Nat) : List (Nat × BitVec 64) :=
  [(600, BitVec.ofNat 64 s3), (536, BitVec.ofNat 64 (s2 + 1)), (576, BitVec.ofNat 64 w.P)]

/-- The registers from there on: R12 is the mount point's end, R13 its start. -/
abbrev rgS (w : W) (q : BitVec 64) (s3 s4 : Nat) : List (Reg64 × BitVec 64) :=
  [(.r15, q), (.r13, BitVec.ofNat 64 (s3 + 1)), (.r12, BitVec.ofNat 64 s4),
    (.rbx, BitVec.ofNat 64 (w.P + w.C.length))]

/-- **The five spaces**, `s4` ending the mount point. -/
structure Five (T : List UInt8) (s0 s1 s2 s3 s4 : Nat) : Prop where
  h0 : T[s0]? = some 32
  f0 : Free T 32 0 s0
  h1 : T[s1]? = some 32
  l1 : s0 + 1 ≤ s1
  f1 : Free T 32 (s0 + 1) s1
  h2 : T[s2]? = some 32
  l2 : s1 + 1 ≤ s2
  f2 : Free T 32 (s1 + 1) s2
  h3 : T[s3]? = some 32
  l3 : s2 + 1 ≤ s3
  f3 : Free T 32 (s2 + 1) s3
  h4 : T[s4]? = some 32
  l4 : s3 + 1 ≤ s4
  f4 : Free T 32 (s3 + 1) s4

end

public section

/-! ## Dead branches -/

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {m n x r : Nat}

theorem dead_ge (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (h : m < n)
    (hn : n < 2 ^ 64) : (SBool.not (.cmp .ult .W64 a b)).eval env ≠ true := fun ht ↦ by
  have h1 := of_decide_eq_false (ult64.symm.trans (of_not_t ht))
  rw [ha, hb, nlit (by omega), nlit hn] at h1
  exact h1 h

theorem dead_gt (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (h : m ≤ n)
    (hn : n < 2 ^ 64) : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env ≠ true :=
  fun ht ↦ by
    have h1 := of_decide_eq_true (above64.symm.trans ht)
    rw [ha, hb, nlit (n := m) (by omega), nlit hn] at h1
    omega

theorem dead_byte (hx : x < 256) (h : env.mem0.get? (env.base r + BitVec.ofNat 64 0) = some (UInt8.ofNat x)) :
    (SBool.not (.cmp .eq .W8 (.load r 0 1) (.lit x))).eval env ≠ true := fun ht ↦ by
  have h1 : CmpOp.apply .eq .W8 (env.load r 0 1) (BitVec.ofNat 64 x) = false := of_not_t ht
  rw [load1, h, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx] at h1
  simp [CmpOp.apply] at h1

/-- 16 bytes or more, as `jae` and `ja` ask it. -/
theorem ge16 (ha : a.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) :
    ((SBool.not (.cmp .ult .W64 a (.lit 16))).eval env = true → 16 ≤ m) ∧
      ((SBool.and (.not (.cmp .ult .W64 a (.lit 15))) (.not (.cmp .eq .W64 a (.lit 15)))).eval env = true → 16 ≤ m) :=
          by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := of_decide_eq_false (ult64.symm.trans (of_not_t h))
    rw [ha, nlit hm, show ((Sym.lit 16).eval env).toNat = 16 from rfl] at h1
    omega
  · have h1 := of_decide_eq_true (above64.symm.trans h)
    rw [ha, nlit hm, show ((Sym.lit 15).eval env).toNat = 15 from rfl] at h1
    omega

/-- `memchr_aligned`'s answer, as the code tests it: found. -/
theorem al1 (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval env = false) :
    env.regs .rax ≠ 0#64 := fun h0 ↦ by
  have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
    false := h
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- And not found. -/
theorem al0 (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval env = true) :
    env.regs .rax ≠ 1#64 := fun h0 ↦ by
  have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
    true := h
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem addv (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (m + n) := by rw [add64, ha, hb, ofNat_add']

theorem subv (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) (h : n ≤ m) :
    (Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (m - n) := by rw [sub64, ha, hb, ofNat_sub' h]

theorem ptrv {q : BitVec 64} (ha : a.eval env = q) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 a b).eval env = q + BitVec.ofNat 64 n := by rw [add64, ha, hb]

theorem ptrv' {q : BitVec 64} (ha : a.eval env = q) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 b a).eval env = q + BitVec.ofNat 64 n := by rw [add64, ha, hb, BitVec.add_comm]

theorem ptrv2 {q : BitVec 64} (ha : a.eval env = q + BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 a b).eval env = q + BitVec.ofNat 64 (m + n) := by rw [add64, ha, hb, addr_add]

end

/-! ## One space after the other -/

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {i : Nat} {T : List UInt8}
  {ex : List (Nat × BitVec 64)} {rg : List (Reg64 × BitVec 64)} {st : MachineState}

/-- **Bytes of the frame that a walk does not write**, `n` from `o`. -/
theorem FmLeaf.frb {L Rs : List Blk} {ex : List (Nat × BitVec 64)} {m : MachineData} {ret : BitVec 64} {lf : Leaf}
    (l : FmLeaf rt S σ0 R m0 σ L ex m [] (fenv m0 [] Rs m ret) k lf st) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (lim : List (Nat × Nat × Nat))
    (hl : writesWithin lf.S lim = true) {o n j : Nat} (hj : j < n) (hn : o + n ≤ fsz + 8)
    (hm : (lim.all fun q ↦ decide (q.1 = 0) && (decide (o + n ≤ q.2.1) || decide (q.2.2 ≤ o))) = true) :
    st.data.dmem.get? (fb m0 + BitVec.ofNat 64 (o + j)) = m.dmem.get? (fb m0 + BitVec.ofNat 64 (o + j)) := by
  refine l.same lim hl _ fun ⟨q, hq, b, sz, hb, h6, h7⟩ ↦ ?_
  have h1 := List.all_eq_true.mp hm q hq
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  rw [h1] at hb
  cases (show some (fb m0, fsz + 8) = some (b, sz) from hb)
  rw [fr_off he.stk hS (by omega), fr_toNat he.stk hS] at h6 h7
  omega

/-- The state at `727`. -/
theorem An.none (h : An M S σ0 R m0 8 σ w ex rg i T st.data) (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok)
    (hpc : st.pc = Host.addrOf (k + 727)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := end727 c hw h.fm hpc

/-- **The constants of the two searches**, as the image has them. -/
theorem vecKs_img (he : Ent rt S σ0 tb m0) {L : List Blk} {m : MachineData} (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m)
    {l0 l1 : Label} {y : Nat} (hl : (l0 = ".LCPI1115_0" ∧ l1 = ".LCPI1115_1" ∧ y = 10) ∨
      (l0 = ".LCPI1115_3" ∧ l1 = ".LCPI1115_4" ∧ y = 32)) : VecKs m.dmem l0 l1 ".LCPI1115_2" y := by
  have key : ∀ (l : Label) (u v : BitVec 64), (l, 16) ∈ topoImageCallees → (l, u.toNat, v.toNat) ∈ topoVectors →
      VecK m.dmem (Kraken.label! l).toBitVec u v := fun l u v h1 h2 ↦ by
    have hr := callee_img h1
    obtain ⟨v1, v2⟩ := he.img.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h2
    have hc := he.img_cb hr
    refine ⟨⟨fun i hi ↦ hB.kept _ (not_zone hc (fun _ _ ↦ not_inBlks_nil) i hi) (hc.1 i hi), hc.2.1⟩, ?_, he.img_word hB hr (o := 8) (n := 8) (show 8 + 8 ≤ 16
        by decide) v2⟩
    have := he.img_word hB hr (o := 0) (n := 8) (v := u.toNat) (show 0 + 8 ≤ 16 by decide) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact v1)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨key _ _ _ (by decide +kernel) (by decide +kernel), key _ _ _ (by decide +kernel) (by decide +kernel),
      key _ _ _ (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨key _ _ _ (by decide +kernel) (by decide +kernel), key _ _ _ (by decide +kernel) (by decide +kernel),
      key _ _ _ (by decide +kernel) (by decide +kernel)⟩

/-- **The second space**: from behind the first one, at `a`. -/
theorem at428 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {n b : Nat}
    {y x g h' : BitVec 64} (h : An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) n b y x g h') (rg0 w T) i T
        st.data)
    {a : Nat} (ha : a ≤ T.length) (h11 : reg st.data .r11 = w.p + BitVec.ofNat 64 i)
    (h14 : reg st.data .r14 = BitVec.ofNat 64 a) (hpc : st.pc = Host.addrOf (k + 428))
    (cont : ∀ st' s, st'.pc = Host.addrOf (k + 466) →
      An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) n b y x g h') (rg0 w T) i T st'.data →
      reg st'.data .r11 = w.p + BitVec.ofNat 64 i → reg st'.data .r13 = BitVec.ofNat 64 (s + 1) → a ≤ s →
      s < T.length → T[s]? = some 32 → Free T 32 a s → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have h12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have v : ∀ ret, (Sym.bin .sub .W64 (.reg .r12) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T.length - a) := fun ret ↦ subv h12 h14 ha
  have u : ∀ ret, (Sym.bin .add .W64 (.reg .r11) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a := fun ret ↦ ptrv h11 h14
  -- At a space, `r` bytes further.
  have found : ∀ st1 r, st1.pc = Host.addrOf (k + 453) →
      An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) n b y x g h')
        ((.r15, w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a) :: (.r14, BitVec.ofNat 64 a) :: rg0 w T) i T st1.data →
      reg st1.data .r11 = w.p + BitVec.ofNat 64 i → reg st1.data .rdx = BitVec.ofNat 64 r → a + r < T.length →
      T[a + r]? = some 32 → Free T 32 a (a + r) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 :=
    fun st1 r p1 h1 r1 r2 h3 h4 h5 ↦ by
      have ht := h1.txt hT
      have e12 : reg st1.data .r12 = BitVec.ofNat 64 T.length := h1.rv (r := .r12) (by simp)
      have e14 : reg st1.data .r14 = BitVec.ofNat 64 a := h1.rv (r := .r14) (by simp)
      have e15 : reg st1.data .r15 = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a := h1.rv (r := .r15) (by simp)
      obtain ⟨rs, hrs⟩ : ∃ rs, rs = [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r), 1)] := ⟨_, rfl⟩
      have v1 : (Sym.bin .add .W64 (.reg .rdx) (.reg .r14)).eval (roE st1.data rs) = BitVec.ofNat 64 (a + r) := by
        exact Eq.trans (addv r2 e14) (congrArg _ (Nat.add_comm _ _))
      have d1 := dead_ge (env := roE st1.data rs) (b := .reg .r12) v1 e12 h3 (by omega)
      have d2 : (SBool.not (.cmp .eq .W8 (.load 0 0 1) (.lit 32))).eval (roE st1.data rs) ≠ true :=
        dead_byte (by decide) (by
          rw [hrs]
          show st1.data.dmem.get? (_ + BitVec.ofNat 64 0) = _
          rw [show (roE st1.data [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r), 1)]).base 0 =
            w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r) from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero, ht.get h3, h4]
          rfl)
      refine PerfCores.ro_walk c.hp s453 (by decide +kernel) [.r13, .r14] (by decide +kernel) p1 rs
        (by rw [hrs]; exact ⟨rfl, trivial⟩) (by rw [hrs]; rfl)
        (by rw [hrs]; exact ⟨ht.piece (by omega) Nat.one_pos, trivial⟩) trivial trivial
        ⟨alias0 (Eq.trans (ptrv2 e15 r2) (by rw [hrs]; rfl)), trivial⟩
        ⟨fun _ _ hc _ _ ↦ absurd hc.2.1 d1, fun _ _ hc _ _ ↦ absurd hc.2.1 d1, fun _ _ hc _ _ ↦ absurd hc.2.1 d2,
          fun _ _ hc _ _ ↦ absurd hc.2.1 d2, fun st2 hr _ hs hk ↦ ?_, trivial⟩
      exact cont st2 (a + r) hs ((h1.sub (rg' := rg0 w T) (fun q hq ↦ List.mem_append_left _ hq) (by simp)).kp hk rfl
          rfl
        rfl) ((hr .r11 _ rfl).trans r1) ((hr .r13 _ rfl).trans (addv (addv e14 r2) rfl)) (by omega) h3 h4 h5
  refine Fm.step0 (j := 450) c.hp w428 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h16 := (ge16 (v _) (by omega)).1 l.hc.1
    have h1 := (((h.leaf hw hT l (d := 0) (rg' := rg0 w T) rfl rfl rfl (fun _ h ↦ h)).addReg (r := .r14)
      ((l.hm.regs .r14 _ rfl).trans h14)).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (u _))).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans h11)
    refine h1.memchr c.hD.memchr c.he c.hS hw hT (j := 450) l.pc (x := 32) (a := a) (by decide)
      (l.hm.regs .rdi _ rfl) ((l.hm.regs .rsi _ rfl).trans (u _)) ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) rfl
          rfl
      (fun _ h ↦ .inr h) fun st2 p2 h2 hr ↦ ?_
    refine Fm.step0 (j := 0) c.hp w450 c.he c.hS' h2.fm p2 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st3 l3 ↦ (h2.leaf hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l3.pc,
        fun st3 l3 ↦ ?_, trivial⟩
    rcases hr with ⟨r1, -⟩ | ⟨-, r, r2, r3, r4, r5⟩
    · exact absurd r1 (al1 l3.hc.1)
    · refine found st3 r l3.pc ((h2.leaf hw hT l3 (d := 8)
        (rg' := (.r15, w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a) :: (.r14, BitVec.ofNat 64 a) :: rg0 w T) rfl rfl rfl
        (by simp))) ((l3.hm.regs .r11 _ rfl).trans (h2.rv (r := .r13) (by simp))) ((l3.hm.regs .rdx _ rfl).trans r3) r2
        r4 r5
  · exact (h.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc
  · have hne : a ≠ T.length := fun h0 ↦ of_ne l.hc.1 (h12.trans (by rw [← h0]; exact h14.symm))
    have h1 := ((h.leaf hw hT l (d := 8) (rg' := rg0 w T) rfl rfl rfl (fun _ h ↦ h)).addReg (r := .r14)
      ((l.hm.regs .r14 _ rfl).trans h14)).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (u _))
    refine byte_loop c.hp s437 (A := .r15) (I := .rdx) (N := .rax) (x := 32) (f := 453) (g := 727) (by decide +kernel)
      (by decide) (a := a) ⟨Nat.le_refl T.length, by omega⟩ 0 st1 (h1.txt hT) (h1.rv (r := .r15) (by simp)) (l.hm.regs
          .rdx _ rfl)
      ((l.hm.regs .rax _ rfl).trans (v _)) (by omega) Free.nil l.pc (fun st2 r p2 hk r2 r3 r4 r5 ↦ ?_)
      fun st2 p2 hk _ ↦ ((h1.sub (ex' := []) (rg' := []) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).kp hk rfl rfl
        rfl).none c hw p2
    exact found st2 r p2 (h1.kp hk rfl rfl rfl) ((hk.regs .r11 rfl).trans ((l.hm.regs .r11 _ rfl).trans h11)) r3 r2 r4
        r5

/-- **The third space**: the root of the mount starts behind it; its place is written to `536`. -/
theorem at466 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {n b : Nat}
    {y x g h' : BitVec 64} (h : An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) n b y x g h') (rg0 w T) i T
        st.data)
    {a : Nat} (ha : a ≤ T.length) (h11 : reg st.data .r11 = w.p + BitVec.ofNat 64 i)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 a) (hpc : st.pc = Host.addrOf (k + 466))
    (cont : ∀ st' s, st'.pc = Host.addrOf (k + 509) →
      An M S σ0 R m0 8 σ w ((536, BitVec.ofNat 64 (s + 1)) :: exF w (w.p + BitVec.ofNat 64 i) n b y x g h')
        ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (s + 1)) :: rg0 w T) i T st'.data → a ≤ s →
      s < T.length → T[s]? = some 32 → Free T 32 a s → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have h12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have v : ∀ ret, (Sym.bin .sub .W64 (.reg .r12) (.reg .r13)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T.length - a) := fun ret ↦ subv h12 h13 ha
  have u : ∀ ret, (Sym.bin .add .W64 (.reg .r11) (.reg .r13)).eval (fenv m0 [] [] st.data ret) =
      w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a := fun ret ↦ ptrv h11 h13
  have found : ∀ st1 r, st1.pc = Host.addrOf (k + 491) →
      An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) n b y x g h')
        ((.r15, w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a) :: (.r13, BitVec.ofNat 64 a) :: rg0 w T) i T st1.data →
      reg st1.data .r11 = w.p + BitVec.ofNat 64 i → reg st1.data .rdx = BitVec.ofNat 64 r → a + r < T.length →
      T[a + r]? = some 32 → Free T 32 a (a + r) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 :=
    fun st1 r p1 h1 r1 r2 h3 h4 h5 ↦ by
      have ht := h1.txt hT
      have e12 : reg st1.data .r12 = BitVec.ofNat 64 T.length := h1.rv (r := .r12) (by simp)
      have e13 : reg st1.data .r13 = BitVec.ofNat 64 a := h1.rv (r := .r13) (by simp)
      have e15 : reg st1.data .r15 = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a := h1.rv (r := .r15) (by simp)
      obtain ⟨ret, hret⟩ : ∃ ret, ret = (Host.addrOf (k + 0)).toBitVec := ⟨_, rfl⟩
      obtain ⟨env, henv⟩ : ∃ env, env = fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r), 1)] st1.data
        ret := ⟨_, rfl⟩
      have er : ∀ r', env.regs r' = reg st1.data r' := fun r' ↦ by rw [henv]; rfl
      have v1 : (Sym.bin .add .W64 (.reg .rdx) (.reg .r13)).eval env = BitVec.ofNat 64 (a + r) := by
        exact Eq.trans (addv ((er _).trans r2) ((er _).trans e13)) (congrArg _ (Nat.add_comm _ _))
      have v2 : (Sym.bin .add .W64 (.bin .add .W64 (.reg .rdx) (.reg .r13)) (.lit 1)).eval env =
          BitVec.ofNat 64 (a + r + 1) := addv v1 rfl
      have d1 := dead_ge (env := env) (b := .reg .r12) v1 ((er _).trans e12) h3 (by omega)
      have d2 : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 32))).eval env ≠ true :=
        dead_byte (by decide) (by
          rw [henv, show (fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r), 1)] st1.data ret).base 1 =
            w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r) from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact (ht.get h3).trans h4)
      have d3 := dead_gt (env := env) (b := .reg .r12) v2 ((er _).trans e12) (by omega) (by omega)
      rw [henv, hret] at d1 d2 d3 v2
      refine Fm.stepR (ex' := exF w (w.p + BitVec.ofNat 64 i) n b y x g h' ++ core m0 w) (j := 0) c.hp w491 c.he c.hS'
        h1.fm [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + r), 1)] p1 rfl rfl ⟨rfl, rfl, trivial⟩ (fun q hq ↦ by
          rw [List.mem_singleton] at hq
          subst hq
          rw [addr_add]
          exact h1.fm.blkWin c.he An.memP (by decide) (by omega)) trivial trivial (fun _ h ↦ nomatch h)
        ⟨alias0 (ptrv2 e15 r2), trivial⟩ [(0, 536, 544)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
        ⟨fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d2,
          fun _ l ↦ absurd l.hc.2.1 d2, fun _ l ↦ absurd l.hc.1 d3, fun st2 l ↦ ?_, trivial⟩
      exact cont st2 (a + r) l.pc ((((h1.leaf hw hT l (d := 8) (rg' := rg0 w T) rfl rfl rfl (by simp)).addReg (r :=
          .r14)
        ((l.hm.regs .r14 _ rfl).trans v2)).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans r1)).add
        (l.word 536 _ (by decide) rfl v2)) (by omega) h3 h4 h5
  refine Fm.step0 (j := 488) c.hp w466 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h16 := (ge16 (v _) (by omega)).1 l.hc.1
    have h1 := (((h.leaf hw hT l (d := 0) (rg' := rg0 w T) rfl rfl rfl (fun _ h ↦ h)).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans h13)).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (u _))).addReg (r := .r14)
      ((l.hm.regs .r14 _ rfl).trans h11)
    refine h1.memchr c.hD.memchr c.he c.hS hw hT (j := 488) l.pc (x := 32) (a := a) (by decide)
      (l.hm.regs .rdi _ rfl) ((l.hm.regs .rsi _ rfl).trans (u _)) ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) rfl
          rfl
      (fun _ h ↦ .inr h) fun st2 p2 h2 hr ↦ ?_
    refine Fm.step0 (j := 0) c.hp w488 c.he c.hS' h2.fm p2 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st3 l3 ↦ (h2.leaf hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l3.pc,
        fun st3 l3 ↦ ?_, trivial⟩
    rcases hr with ⟨r1, -⟩ | ⟨-, r, r2, r3, r4, r5⟩
    · exact absurd r1 (al1 l3.hc.1)
    · refine found st3 r l3.pc ((h2.leaf hw hT l3 (d := 8)
        (rg' := (.r15, w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 a) :: (.r13, BitVec.ofNat 64 a) :: rg0 w T) rfl rfl rfl
        (by simp))) ((l3.hm.regs .r11 _ rfl).trans (h2.rv (r := .r14) (by simp))) ((l3.hm.regs .rdx _ rfl).trans r3) r2
        r4 r5
  · exact (h.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc
  · have hne : a ≠ T.length := fun h0 ↦ of_ne l.hc.1 (h12.trans (by rw [← h0]; exact h13.symm))
    have h1 := ((h.leaf hw hT l (d := 8) (rg' := rg0 w T) rfl rfl rfl (fun _ h ↦ h)).addReg (r := .r13)
      ((l.hm.regs .r13 _ rfl).trans h13)).addReg (r := .r15) ((l.hm.regs .r15 _ rfl).trans (u _))
    refine byte_loop c.hp s475 (A := .r15) (I := .rdx) (N := .rax) (x := 32) (f := 491) (g := 727) (by decide +kernel)
      (by decide) (a := a) ⟨Nat.le_refl T.length, by omega⟩ 0 st1 (h1.txt hT) (h1.rv (r := .r15) (by simp)) (l.hm.regs
          .rdx _ rfl)
      ((l.hm.regs .rax _ rfl).trans (v _)) (by omega) Free.nil l.pc (fun st2 r p2 hk r2 r3 r4 r5 ↦ ?_)
      fun st2 p2 hk _ ↦ ((h1.sub (ex' := []) (rg' := []) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).kp hk rfl rfl
        rfl).none c hw p2
    exact found st2 r p2 (h1.kp hk rfl rfl rfl) ((hk.regs .r11 rfl).trans ((l.hm.regs .r11 _ rfl).trans h11)) r3 r2 r4
        r5

/-- **The fourth space**: the mount point starts behind it; its place is written to `600`, and the split's start. -/
theorem at509 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {a : Nat}
    {y x g h' : BitVec 64} (h : An M S σ0 R m0 8 σ w (exG w (w.p + BitVec.ofNat 64 i) T.length a y x g h')
      ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (a + 1)) :: rg0 w T) i T st.data)
    (ha : a + 1 ≤ T.length) (hpc : st.pc = Host.addrOf (k + 509))
    (cont : ∀ st' s, st'.pc = Host.addrOf (k + 551) →
      An M S σ0 R m0 8 σ w ((600, BitVec.ofNat 64 s) :: (536, BitVec.ofNat 64 (a + 1)) ::
          exF w (w.p + BitVec.ofNat 64 i) T.length (s + 1) (BitVec.ofNat 64 (s + 1)) x g h')
        ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (s + 1)) :: (.r13, BitVec.ofNat 64 (s + 1)) ::
          rg0 w T) i T st'.data → a + 1 ≤ s →
      s < T.length → T[s]? = some 32 → Free T 32 (a + 1) s → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have h12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have h14 : reg st.data .r14 = BitVec.ofNat 64 (a + 1) := h.rv (r := .r14) (by simp)
  have h15 : reg st.data .r15 = w.p + BitVec.ofNat 64 i := h.rv (r := .r15) (by simp)
  have v : ∀ ret, (Sym.bin .sub .W64 (.reg .r12) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T.length - (a + 1)) := fun ret ↦ subv h12 h14 ha
  have u : ∀ ret, (Sym.bin .add .W64 (.reg .r15) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1) := fun ret ↦ ptrv h15 h14
  have found : ∀ st1 r, st1.pc = Host.addrOf (k + 531) →
      An M S σ0 R m0 8 σ w (exG w (w.p + BitVec.ofNat 64 i) T.length a y x g h')
        ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (a + 1)) :: rg0 w T) i T st1.data →
      reg st1.data .rcx = BitVec.ofNat 64 r → a + 1 + r < T.length →
      T[a + 1 + r]? = some 32 → Free T 32 (a + 1) (a + 1 + r) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 :=
    fun st1 r p1 h1 r2 h3 h4 h5 ↦ by
      have ht := h1.txt hT
      have e12 : reg st1.data .r12 = BitVec.ofNat 64 T.length := h1.rv (r := .r12) (by simp)
      have e14 : reg st1.data .r14 = BitVec.ofNat 64 (a + 1) := h1.rv (r := .r14) (by simp)
      have e15 : reg st1.data .r15 = w.p + BitVec.ofNat 64 i := h1.rv (r := .r15) (by simp)
      obtain ⟨ret, hret⟩ : ∃ ret, ret = (Host.addrOf (k + 594)).toBitVec := ⟨_, rfl⟩
      obtain ⟨env, henv⟩ : ∃ env, env = fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)]
        st1.data ret := ⟨_, rfl⟩
      have er : ∀ r', env.regs r' = reg st1.data r' := fun r' ↦ by rw [henv]; rfl
      have v1 : (Sym.bin .add .W64 (.reg .rcx) (.reg .r14)).eval env = BitVec.ofNat 64 (a + 1 + r) := by
        exact Eq.trans (addv ((er _).trans r2) ((er _).trans e14)) (congrArg _ (Nat.add_comm _ _))
      have v2 : (Sym.bin .add .W64 (.bin .add .W64 (.reg .r14) (.reg .rcx)) (.lit 1)).eval env =
          BitVec.ofNat 64 (a + 1 + r + 1) := addv (addv ((er _).trans e14) ((er _).trans r2)) rfl
      have v3 : (Sym.bin .add .W64 (.reg .r15) (.bin .add .W64 (.reg .rcx) (.reg .r14))).eval env =
          w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r) := ptrv ((er _).trans e15) v1
      have d1 := dead_ge (env := env) (b := .reg .r12) v1 ((er _).trans e12) h3 (by omega)
      have d2 : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 32))).eval env ≠ true :=
        dead_byte (by decide) (by
          rw [henv, show (fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)] st1.data ret).base 1 =
            w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r) from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact (ht.get h3).trans h4)
      have d3 := dead_gt (env := env) (b := .reg .r12) v2 ((er _).trans e12) (by omega) (by omega)
      rw [henv, hret] at d1 d2 d3 v1 v2 v3
      refine Fm.stepR (ex' := [(536, BitVec.ofNat 64 (a + 1)), (16, BitVec.ofNat 64 T.length),
          (24, w.p + BitVec.ofNat 64 i), (32, BitVec.ofNat 64 T.length), (48, BitVec.ofNat 64 T.length), (56, x), (64,
              g),
          (576, BitVec.ofNat 64 w.P)] ++ core m0 w) (j := 594) c.hp w531 c.he c.hS'
        h1.fm [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)] p1 rfl rfl ⟨rfl, rfl, trivial⟩ (fun q hq ↦ by
          rw [List.mem_singleton] at hq
          subst hq
          rw [addr_add]
          exact h1.fm.blkWin c.he An.memP (by decide) (by omega)) trivial trivial (fun _ h ↦ nomatch h)
        ⟨alias0 v3, trivial⟩ [(0, 0, 16), (0, 40, 48), (0, 73, 74), (0, 600, 608)] (by decide +kernel) rfl
        (by simp) rfl
        ⟨fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d2,
          fun _ l ↦ absurd l.hc.2.1 d2, fun _ l ↦ absurd l.hc.1 d3, fun st2 l ↦ ?_, trivial⟩
      have hwin : ∀ q ∈ [((w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1) : Blk)], Win S m0 st1.data q :=
        fun q hq ↦ by
          rw [List.mem_singleton] at hq
          subst hq
          rw [addr_add]
          exact h1.fm.blkWin c.he An.memP (by decide) (by omega)
      -- The word at `72` is not written on this path.
      have h72 : WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 h'.toNat :=
        (h1.fm.fr.saved (72, h') (by simp)).of_agree fun j hj ↦ by
          rw [addr_add]
          exact l.frb (o := 72) (n := 8) c.he c.hS' [(0, 8, 16), (0, 40, 48), (0, 600, 608)] (by decide +kernel) hj
            (by decide) (by decide +kernel)
      have h2 := ((((((h1.leaf hw hT l (d := 8)
        (rg' := (.r15, w.p + BitVec.ofNat 64 i) :: rg0 w T) rfl rfl rfl (by simp)).addReg (r := .r14)
        ((l.hm.regs .r14 _ rfl).trans v2)).addReg (r := .r13) ((l.hm.regs .r13 _ rfl).trans v2)).add
        (l.word 600 _ (by decide) rfl v1)).add (l.word 8 _ (by decide) rfl v2)).add (l.word 40 _ (by decide) rfl
            v2)).add
        h72
      refine cont st2 (a + 1 + r) l.pc (h2.sub (fun q hq ↦ ?_) (fun q hq ↦ ?_)) (by omega) h3 h4 h5
      · simp only [spw, exF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [rg0, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  refine Fm.step0 (j := 528) c.hp w509 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h16 := (ge16 (v _) (by omega)).2 l.hc.1
    have h1 := h.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h
    refine h1.memchr c.hD.memchr c.he c.hS hw hT (j := 528) l.pc (x := 32) (a := a + 1) (by decide)
      (l.hm.regs .rdi _ rfl) ((l.hm.regs .rsi _ rfl).trans (u _)) ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) rfl
          rfl
      (fun _ h ↦ .inr h) fun st2 p2 h2 hr ↦ ?_
    refine Fm.step0 (j := 0) c.hp w528 c.he c.hS' h2.fm p2 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st3 l3 ↦ (h2.leaf hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l3.pc,
        fun st3 l3 ↦ ?_, trivial⟩
    rcases hr with ⟨r1, -⟩ | ⟨-, r, r2, r3, r4, r5⟩
    · exact absurd r1 (al1 l3.hc.1)
    · exact found st3 r l3.pc (h2.leaf hw hT l3 (d := 8) rfl rfl rfl fun _ h ↦ h) ((l3.hm.regs .rcx _ rfl).trans r3) r2
        r4 r5
  · exact (h.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).none c hw l.pc
  · have hne : a + 1 ≠ T.length := fun h0 ↦ of_ne l.hc.1 (h12.trans (by rw [← h0]; exact h14.symm))
    have h1 := h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h
    refine byte_loop c.hp s518 (A := .rsi) (I := .rcx) (N := .rdx) (x := 32) (f := 531) (g := 727) (by decide +kernel)
      (by decide) (a := a + 1) ⟨Nat.le_refl T.length, by omega⟩ 0 st1 (h1.txt hT) ((l.hm.regs .rsi _ rfl).trans (u _))
      (l.hm.regs .rcx _ rfl)
      ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) Free.nil l.pc (fun st2 r p2 hk r2 r3 r4 r5 ↦ ?_)
      fun st2 p2 hk _ ↦ ((h1.sub (ex' := []) (rg' := []) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).kp hk rfl rfl
        rfl).none c hw p2
    exact found st2 r p2 (h1.kp hk rfl rfl rfl) r3 r2 r4 r5

/-- **The fifth space**, or none: `next_back` is called on the split of the rest, or on a finished one. -/
theorem at551 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {a s2 : Nat}
    {y x g h' : BitVec 64} (h : An M S σ0 R m0 8 σ w ((600, BitVec.ofNat 64 a) :: (536, BitVec.ofNat 64 (s2 + 1)) ::
          exF w (w.p + BitVec.ofNat 64 i) T.length (a + 1) y x g h')
      ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (a + 1)) :: (.r13, BitVec.ofNat 64 (a + 1)) ::
        rg0 w T) i T st.data)
    (ha : a + 1 ≤ T.length) (hpc : st.pc = Host.addrOf (k + 551))
    (cont : ∀ st' s, (st'.pc = Kraken.label! splitBackLabel ∧ retOf st'.data = Host.addrOf (k + 594)) →
      reg st'.data .rdi = fb m0 + BitVec.ofNat 64 8 →
      An M S σ0 R m0 0 σ w (spw (w.p + BitVec.ofNat 64 i) T.length (s + 1) T.length
        (BitVec.ofNat 64 (s + 1)) x g h' ++ exS w s2 a)
        (rgS w (w.p + BitVec.ofNat 64 i) a s) i T st'.data → a + 1 ≤ s →
      s < T.length → T[s]? = some 32 → Free T 32 (a + 1) s → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st')
    (last : ∀ st', (st'.pc = Kraken.label! splitBackLabel ∧ retOf st'.data = Host.addrOf (k + 594)) →
      reg st'.data .rdi = fb m0 + BitVec.ofNat 64 8 → An M S σ0 R m0 0 σ w [] [] i T st'.data →
      st'.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1 → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have h12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have h14 : reg st.data .r14 = BitVec.ofNat 64 (a + 1) := h.rv (r := .r14) (by simp)
  have h15 : reg st.data .r15 = w.p + BitVec.ofNat 64 i := h.rv (r := .r15) (by simp)
  have v : ∀ ret, (Sym.bin .sub .W64 (.reg .r12) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      BitVec.ofNat 64 (T.length - (a + 1)) := fun ret ↦ subv h12 h14 ha
  have u : ∀ ret, (Sym.bin .add .W64 (.reg .r15) (.reg .r14)).eval (fenv m0 [] [] st.data ret) =
      w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1) := fun ret ↦ ptrv h15 h14
  -- No fifth space.
  have fin : ∀ st1, st1.pc = Host.addrOf (k + 585) → An M S σ0 R m0 8 σ w [] [] i T st1.data →
      Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 := fun st1 p1 h1 ↦ by
    refine Fm.step0 (j := 594) c.hp w585 c.he c.hS' h1.fm p1 rfl [(0, 0, 8), (0, 40, 48), (0, 73, 74)]
      (by decide +kernel) rfl (fun _ h ↦ h) rfl ⟨fun st2 l ↦ ?_, trivial⟩
    refine last st2 l.pc ((l.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8))
      (h1.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h) ?_
    have h2 := word_written l.hm (r := 0) (o := 73) (n := 1) (b := fb m0) (sz := fsz + 8) rfl (by decide) (v := .lit 1)
      (by decide +kernel) (show (BitVec.ofNat 64 1).toNat < 256 ^ 1 by decide)
    have h3 := h2.byte (i := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
    exact h3.trans (show some (UInt8.ofNat ((BitVec.ofNat 64 1).toNat / 256 ^ 0)) = some 1 by decide)
  have found : ∀ st1 r, st1.pc = Host.addrOf (k + 573) →
      An M S σ0 R m0 8 σ w ((600, BitVec.ofNat 64 a) :: (536, BitVec.ofNat 64 (s2 + 1)) ::
          exF w (w.p + BitVec.ofNat 64 i) T.length (a + 1) y x g h')
        ((.r15, w.p + BitVec.ofNat 64 i) :: (.r14, BitVec.ofNat 64 (a + 1)) :: (.r13, BitVec.ofNat 64 (a + 1)) ::
          rg0 w T) i T st1.data →
      reg st1.data .rcx = BitVec.ofNat 64 r → a + 1 + r < T.length →
      T[a + 1 + r]? = some 32 → Free T 32 (a + 1) (a + 1 + r) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st1 :=
    fun st1 r p1 h1 r2 h3 h4 h5 ↦ by
      have ht := h1.txt hT
      have e12 : reg st1.data .r12 = BitVec.ofNat 64 T.length := h1.rv (r := .r12) (by simp)
      have e14 : reg st1.data .r14 = BitVec.ofNat 64 (a + 1) := h1.rv (r := .r14) (by simp)
      have e15 : reg st1.data .r15 = w.p + BitVec.ofNat 64 i := h1.rv (r := .r15) (by simp)
      obtain ⟨ret, hret⟩ : ∃ ret, ret = (Host.addrOf (k + 594)).toBitVec := ⟨_, rfl⟩
      obtain ⟨env, henv⟩ : ∃ env, env = fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)]
        st1.data ret := ⟨_, rfl⟩
      have er : ∀ r', env.regs r' = reg st1.data r' := fun r' ↦ by rw [henv]; rfl
      have v1 : (Sym.bin .add .W64 (.reg .rcx) (.reg .r14)).eval env = BitVec.ofNat 64 (a + 1 + r) := by
        exact Eq.trans (addv ((er _).trans r2) ((er _).trans e14)) (congrArg _ (Nat.add_comm _ _))
      have v2 : (Sym.bin .add .W64 (.bin .add .W64 (.reg .r14) (.reg .rcx)) (.lit 1)).eval env =
          BitVec.ofNat 64 (a + 1 + r + 1) := addv (addv ((er _).trans e14) ((er _).trans r2)) rfl
      have v3 : (Sym.bin .add .W64 (.reg .r15) (.bin .add .W64 (.reg .rcx) (.reg .r14))).eval env =
          w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r) := ptrv ((er _).trans e15) v1
      have d1 := dead_ge (env := env) (b := .reg .r12) v1 ((er _).trans e12) h3 (by omega)
      have d2 : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 32))).eval env ≠ true :=
        dead_byte (by decide) (by
          rw [henv, show (fenv m0 [] [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)] st1.data ret).base 1 =
            w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r) from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact (ht.get h3).trans h4)
      rw [henv, hret] at d1 d2 v1 v2 v3
      have hwin : ∀ q ∈ [((w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1) : Blk)], Win S m0 st1.data q :=
        fun q hq ↦ by
          rw [List.mem_singleton] at hq
          subst hq
          rw [addr_add]
          exact h1.fm.blkWin c.he An.memP (by decide) (by omega)
      refine Fm.stepR (ex' := ([(600, BitVec.ofNat 64 a), (536, BitVec.ofNat 64 (s2 + 1)), (16, BitVec.ofNat 64
          T.length),
          (24, w.p + BitVec.ofNat 64 i), (32, BitVec.ofNat 64 T.length), (48, BitVec.ofNat 64 T.length), (56, x), (64,
              g),
          (576, BitVec.ofNat 64 w.P)] : List (Nat × BitVec 64)) ++ core m0 w) (j := 594) c.hp w573 c.he c.hS'
        h1.fm [(w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (a + 1 + r), 1)] p1 rfl rfl ⟨rfl, rfl, trivial⟩ hwin trivial
        trivial (fun _ h ↦ nomatch h) ⟨alias0 v3, trivial⟩ [(0, 0, 16), (0, 40, 48), (0, 73, 74)] (by decide +kernel)
            rfl
        (by simp) rfl
        ⟨fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d2,
          fun _ l ↦ absurd l.hc.2.1 d2, fun st2 l ↦ ?_, trivial⟩
      have h72 : WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 h'.toNat :=
        (h1.fm.fr.saved (72, h') (by simp)).of_agree fun j hj ↦ by
          rw [addr_add]
          exact l.frb (o := 72) (n := 8) c.he c.hS' [(0, 0, 16), (0, 40, 48)] (by decide +kernel) hj (by decide)
            (by decide +kernel)
      have h2 := ((((h1.leaf hw hT l (d := 0) (rg' := [(.r15, w.p + BitVec.ofNat 64 i),
        (.r13, BitVec.ofNat 64 (a + 1)), (.rbx, BitVec.ofNat 64 (w.P + w.C.length))]) rfl rfl rfl (by simp)).addReg
        (r := .r12) ((l.hm.regs .r12 _ rfl).trans v1)).add (l.word 8 _ (by decide) rfl v2)).add
        (l.word 40 _ (by decide) rfl v2)).add h72
      refine cont st2 (a + 1 + r) l.pc ((l.hm.regs .rdi _ rfl).trans (eval_ptr (sz := fsz + 8) rfl 8))
        (h2.sub (fun q hq ↦ ?_) (fun q hq ↦ ?_)) (by omega) h3 h4 h5
      · simp only [spw, exS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [rgS, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp
  refine Fm.step0 (j := 570) c.hp w551 c.he c.hS' h.fm hpc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h16 := (ge16 (v _) (by omega)).2 l.hc.1
    have h1 := h.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h
    refine h1.memchr c.hD.memchr c.he c.hS hw hT (j := 570) l.pc (x := 32) (a := a + 1) (by decide)
      (l.hm.regs .rdi _ rfl) ((l.hm.regs .rsi _ rfl).trans (u _)) ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) rfl
          rfl
      (fun _ h ↦ .inr h) fun st2 p2 h2 hr ↦ ?_
    refine Fm.step0 (j := 0) c.hp w570 c.he c.hS' h2.fm p2 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st3 l3 ↦ fin st3 l3.pc ((h2.leaf hw hT l3 (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).sub
        (fun _ h ↦ nomatch h) fun _ h ↦ h), fun st3 l3 ↦ ?_, trivial⟩
    rcases hr with ⟨r1, -⟩ | ⟨-, r, r2, r3, r4, r5⟩
    · exact absurd r1 (al1 l3.hc.1)
    · exact found st3 r l3.pc (h2.leaf hw hT l3 (d := 8) rfl rfl rfl fun _ h ↦ h) ((l3.hm.regs .rcx _ rfl).trans r3) r2
        r4 r5
  · exact fin st1 l.pc ((h.leaf hw hT l (d := 8) (rg' := []) rfl rfl rfl (fun _ h ↦ nomatch h)).sub
      (fun _ h ↦ nomatch h) fun _ h ↦ h)
  · have hne : a + 1 ≠ T.length := fun h0 ↦ of_ne l.hc.1 (h12.trans (by rw [← h0]; exact h14.symm))
    have h1 := h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h
    refine byte_loop c.hp s560 (A := .rsi) (I := .rcx) (N := .rdx) (x := 32) (f := 573) (g := 585) (by decide +kernel)
      (by decide) (a := a + 1) ⟨Nat.le_refl T.length, by omega⟩ 0 st1 (h1.txt hT) ((l.hm.regs .rsi _ rfl).trans (u _))
      (l.hm.regs .rcx _ rfl)
      ((l.hm.regs .rdx _ rfl).trans (v _)) (by omega) Free.nil l.pc (fun st2 r p2 hk r2 r3 r4 r5 ↦ ?_)
      fun st2 p2 hk _ ↦ fin st2 p2 ((h1.sub (ex' := []) (rg' := []) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).kp hk
        rfl rfl rfl)
    exact found st2 r p2 (h1.kp hk rfl rfl rfl) r3 r2 r4 r5

/-- **From `343`**: the five fields, then the first call of `next_back`. -/
theorem at343 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    {y x g h' : BitVec 64} (h : An M S σ0 R m0 8 σ w (exF w (w.p + BitVec.ofNat 64 i) T.length 0 y x g h') (rg0 w T) i T
      st.data) (h11 : reg st.data .r11 = w.p + BitVec.ofNat 64 i) (hax : reg st.data .rax = 0#64)
    (hpc : st.pc = Host.addrOf (k + 343))
    (cont : ∀ st' s0 s1 s2 s3 s4, Five T s0 s1 s2 s3 s4 → s4 < T.length →
      (st'.pc = Kraken.label! splitBackLabel ∧ retOf st'.data = Host.addrOf (k + 594)) →
      reg st'.data .rdi = fb m0 + BitVec.ofNat 64 8 →
      An M S σ0 R m0 0 σ w (spw (w.p + BitVec.ofNat 64 i) T.length (s4 + 1) T.length
        (BitVec.ofNat 64 (s4 + 1)) x g h' ++ exS w s2 s3)
        (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st'.data → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st')
    (last : ∀ st', (st'.pc = Kraken.label! splitBackLabel ∧ retOf st'.data = Host.addrOf (k + 594)) →
      reg st'.data .rdi = fb m0 + BitVec.ofNat 64 8 → An M S σ0 R m0 0 σ w [] [] i T st'.data →
      st'.data.dmem.get? (fb m0 + BitVec.ofNat 64 73) = some 1 → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  have h12 : reg st.data .r12 = BitVec.ofNat 64 T.length := h.rv (r := .r12) (by simp)
  have hK : VecKs st.data.dmem ".LCPI1115_3" ".LCPI1115_4" ".LCPI1115_2" 32 := vecKs_img c.he h.fm.body
    (.inr ⟨rfl, rfl, rfl⟩)
  refine sp_scan c.hp (h.txt hT) (by omega) hK h11 h12 hax hpc (fun st1 s0 p1 hk1 l0 r0 t0 f0 ↦ ?_)
    fun st1 p1 hk1 ↦ (h.kp hk1 rfl rfl rfl).none c hw p1
  refine at428 c hw hT (h.kp hk1 rfl rfl rfl) (a := s0 + 1) (by omega) ((hk1.regs .r11 rfl).trans h11) r0 p1
    fun st2 s1 p2 h2 r2 q2 l1 m1 t1 f1 ↦ ?_
  refine at466 c hw hT h2 (a := s1 + 1) (by omega) r2 q2 p2 fun st3 s2 p3 h3 l2 m2 t2 f2 ↦ ?_
  refine at509 c hw hT (a := s2) h3 (by omega) p3 fun st4 s3 p4 h4 l3 m3 t3 f3 ↦ ?_
  exact at551 c hw hT (a := s3) h4 (by omega) p4 (fun st5 s4 p5 q5 h5 l4 m4 t4 f4 ↦
    cont st5 s0 s1 s2 s3 s4 ⟨t0, f0, t1, l1, f1, t2, l2, f2, t3, l3, f3, t4, l4, f4⟩ m4 p5 q5 h5) last

end

end

end ProverAsm.Runtime.Topo.Mount
