module

public import ProverAsm.Bus.X64.Products.RL.B.Walks.Coarsen0
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Coarsen1
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Coarsen2
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Job0
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Job1
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Job2
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Disp0
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Disp1
public import ProverAsm.Bus.X64.Products.RL.B.Walks.Disp2

/-!
# `RL`'s scalar message: every walk, for the three trees

Per cut at directive `i` of `turn k`, `e<i>`: the walk from `cutAt k i` passes `walkOk` for `k = 0, 1, 2`
(the trees' modules `Walks/<part><k>`); `p<i>`: the allocations' and the frees' walks pass `plainOk`.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

public section

theorem e6371 : ∀ k < 3, walkOk k (cutAt k 6371) (tgts k) (run code jumpTargets (stops k) (cutAt k 6371).i (cutAt k 6371).S) = true
  | 0, _ => e6371_0
  | 1, _ => e6371_1
  | 2, _ => e6371_2
  | _ + 3, h => absurd h (by omega)

theorem e6394 : ∀ k < 3, walkOk k (cutAt k 6394) (tgts k) (run code jumpTargets (stops k) (cutAt k 6394).i (cutAt k 6394).S) = true
  | 0, _ => e6394_0
  | 1, _ => e6394_1
  | 2, _ => e6394_2
  | _ + 3, h => absurd h (by omega)

theorem e6399 : ∀ k < 3, walkOk k (cutAt k 6399) (tgts k) (run code jumpTargets (stops k) (cutAt k 6399).i (cutAt k 6399).S) = true
  | 0, _ => e6399_0
  | 1, _ => e6399_1
  | 2, _ => e6399_2
  | _ + 3, h => absurd h (by omega)

theorem e6413 : ∀ k < 3, walkOk k (cutAt k 6413) (tgts k) (run code jumpTargets (stops k) (cutAt k 6413).i (cutAt k 6413).S) = true
  | 0, _ => e6413_0
  | 1, _ => e6413_1
  | 2, _ => e6413_2
  | _ + 3, h => absurd h (by omega)

theorem e6416 : ∀ k < 3, walkOk k (cutAt k 6416) (tgts k) (run code jumpTargets (stops k) (cutAt k 6416).i (cutAt k 6416).S) = true
  | 0, _ => e6416_0
  | 1, _ => e6416_1
  | 2, _ => e6416_2
  | _ + 3, h => absurd h (by omega)

theorem e6427 : ∀ k < 3, walkOk k (cutAt k 6427) (tgts k) (run code jumpTargets (stops k) (cutAt k 6427).i (cutAt k 6427).S) = true
  | 0, _ => e6427_0
  | 1, _ => e6427_1
  | 2, _ => e6427_2
  | _ + 3, h => absurd h (by omega)

theorem e6431 : ∀ k < 3, walkOk k (cutAt k 6431) (tgts k) (run code jumpTargets (stops k) (cutAt k 6431).i (cutAt k 6431).S) = true
  | 0, _ => e6431_0
  | 1, _ => e6431_1
  | 2, _ => e6431_2
  | _ + 3, h => absurd h (by omega)

theorem e6433 : ∀ k < 3, walkOk k (cutAt k 6433) (tgts k) (run code jumpTargets (stops k) (cutAt k 6433).i (cutAt k 6433).S) = true
  | 0, _ => e6433_0
  | 1, _ => e6433_1
  | 2, _ => e6433_2
  | _ + 3, h => absurd h (by omega)

theorem e6438 : ∀ k < 3, walkOk k (cutAt k 6438) (tgts k) (run code jumpTargets (stops k) (cutAt k 6438).i (cutAt k 6438).S) = true
  | 0, _ => e6438_0
  | 1, _ => e6438_1
  | 2, _ => e6438_2
  | _ + 3, h => absurd h (by omega)

theorem e6441 : ∀ k < 3, walkOk k (cutAt k 6441) (tgts k) (run code jumpTargets (stops k) (cutAt k 6441).i (cutAt k 6441).S) = true
  | 0, _ => e6441_0
  | 1, _ => e6441_1
  | 2, _ => e6441_2
  | _ + 3, h => absurd h (by omega)

theorem e6453 : ∀ k < 3, walkOk k (cutAt k 6453) (tgts k) (run code jumpTargets (stops k) (cutAt k 6453).i (cutAt k 6453).S) = true
  | 0, _ => e6453_0
  | 1, _ => e6453_1
  | 2, _ => e6453_2
  | _ + 3, h => absurd h (by omega)

theorem e6475 : ∀ k < 3, walkOk k (cutAt k 6475) (tgts k) (run code jumpTargets (stops k) (cutAt k 6475).i (cutAt k 6475).S) = true
  | 0, _ => e6475_0
  | 1, _ => e6475_1
  | 2, _ => e6475_2
  | _ + 3, h => absurd h (by omega)

theorem e6476 : ∀ k < 3, walkOk k (cutAt k 6476) (tgts k) (run code jumpTargets (stops k) (cutAt k 6476).i (cutAt k 6476).S) = true
  | 0, _ => e6476_0
  | 1, _ => e6476_1
  | 2, _ => e6476_2
  | _ + 3, h => absurd h (by omega)

theorem e6480 : ∀ k < 3, walkOk k (cutAt k 6480) (tgts k) (run code jumpTargets (stops k) (cutAt k 6480).i (cutAt k 6480).S) = true
  | 0, _ => e6480_0
  | 1, _ => e6480_1
  | 2, _ => e6480_2
  | _ + 3, h => absurd h (by omega)

theorem e6486 : ∀ k < 3, walkOk k (cutAt k 6486) (tgts k) (run code jumpTargets (stops k) (cutAt k 6486).i (cutAt k 6486).S) = true
  | 0, _ => e6486_0
  | 1, _ => e6486_1
  | 2, _ => e6486_2
  | _ + 3, h => absurd h (by omega)

theorem e6498 : ∀ k < 3, walkOk k (cutAt k 6498) (tgts k) (run code jumpTargets (stops k) (cutAt k 6498).i (cutAt k 6498).S) = true
  | 0, _ => e6498_0
  | 1, _ => e6498_1
  | 2, _ => e6498_2
  | _ + 3, h => absurd h (by omega)

theorem e6504 : ∀ k < 3, walkOk k (cutAt k 6504) (tgts k) (run code jumpTargets (stops k) (cutAt k 6504).i (cutAt k 6504).S) = true
  | 0, _ => e6504_0
  | 1, _ => e6504_1
  | 2, _ => e6504_2
  | _ + 3, h => absurd h (by omega)

theorem e6507 : ∀ k < 3, walkOk k (cutAt k 6507) (tgts k) (run code jumpTargets (stops k) (cutAt k 6507).i (cutAt k 6507).S) = true
  | 0, _ => e6507_0
  | 1, _ => e6507_1
  | 2, _ => e6507_2
  | _ + 3, h => absurd h (by omega)

theorem e6518 : ∀ k < 3, walkOk k (cutAt k 6518) (tgts k) (run code jumpTargets (stops k) (cutAt k 6518).i (cutAt k 6518).S) = true
  | 0, _ => e6518_0
  | 1, _ => e6518_1
  | 2, _ => e6518_2
  | _ + 3, h => absurd h (by omega)

theorem e6522 : ∀ k < 3, walkOk k (cutAt k 6522) (tgts k) (run code jumpTargets (stops k) (cutAt k 6522).i (cutAt k 6522).S) = true
  | 0, _ => e6522_0
  | 1, _ => e6522_1
  | 2, _ => e6522_2
  | _ + 3, h => absurd h (by omega)

theorem e6524 : ∀ k < 3, walkOk k (cutAt k 6524) (tgts k) (run code jumpTargets (stops k) (cutAt k 6524).i (cutAt k 6524).S) = true
  | 0, _ => e6524_0
  | 1, _ => e6524_1
  | 2, _ => e6524_2
  | _ + 3, h => absurd h (by omega)

theorem e6529 : ∀ k < 3, walkOk k (cutAt k 6529) (tgts k) (run code jumpTargets (stops k) (cutAt k 6529).i (cutAt k 6529).S) = true
  | 0, _ => e6529_0
  | 1, _ => e6529_1
  | 2, _ => e6529_2
  | _ + 3, h => absurd h (by omega)

theorem e6532 : ∀ k < 3, walkOk k (cutAt k 6532) (tgts k) (run code jumpTargets (stops k) (cutAt k 6532).i (cutAt k 6532).S) = true
  | 0, _ => e6532_0
  | 1, _ => e6532_1
  | 2, _ => e6532_2
  | _ + 3, h => absurd h (by omega)

theorem e6544 : ∀ k < 3, walkOk k (cutAt k 6544) (tgts k) (run code jumpTargets (stops k) (cutAt k 6544).i (cutAt k 6544).S) = true
  | 0, _ => e6544_0
  | 1, _ => e6544_1
  | 2, _ => e6544_2
  | _ + 3, h => absurd h (by omega)

theorem e6566 : ∀ k < 3, walkOk k (cutAt k 6566) (tgts k) (run code jumpTargets (stops k) (cutAt k 6566).i (cutAt k 6566).S) = true
  | 0, _ => e6566_0
  | 1, _ => e6566_1
  | 2, _ => e6566_2
  | _ + 3, h => absurd h (by omega)

theorem e6567 : ∀ k < 3, walkOk k (cutAt k 6567) (tgts k) (run code jumpTargets (stops k) (cutAt k 6567).i (cutAt k 6567).S) = true
  | 0, _ => e6567_0
  | 1, _ => e6567_1
  | 2, _ => e6567_2
  | _ + 3, h => absurd h (by omega)

theorem e6571 : ∀ k < 3, walkOk k (cutAt k 6571) (tgts k) (run code jumpTargets (stops k) (cutAt k 6571).i (cutAt k 6571).S) = true
  | 0, _ => e6571_0
  | 1, _ => e6571_1
  | 2, _ => e6571_2
  | _ + 3, h => absurd h (by omega)

theorem e6577 : ∀ k < 3, walkOk k (cutAt k 6577) (tgts k) (run code jumpTargets (stops k) (cutAt k 6577).i (cutAt k 6577).S) = true
  | 0, _ => e6577_0
  | 1, _ => e6577_1
  | 2, _ => e6577_2
  | _ + 3, h => absurd h (by omega)

theorem e6589 : ∀ k < 3, walkOk k (cutAt k 6589) (tgts k) (run code jumpTargets (stops k) (cutAt k 6589).i (cutAt k 6589).S) = true
  | 0, _ => e6589_0
  | 1, _ => e6589_1
  | 2, _ => e6589_2
  | _ + 3, h => absurd h (by omega)

theorem e6662 : ∀ k < 3, walkOk k (cutAt k 6662) (tgts k) (run code jumpTargets (stops k) (cutAt k 6662).i (cutAt k 6662).S) = true
  | 0, _ => e6662_0
  | 1, _ => e6662_1
  | 2, _ => e6662_2
  | _ + 3, h => absurd h (by omega)

theorem e6686 : ∀ k < 3, walkOk k (cutAt k 6686) (tgts k) (run code jumpTargets (stops k) (cutAt k 6686).i (cutAt k 6686).S) = true
  | 0, _ => e6686_0
  | 1, _ => e6686_1
  | 2, _ => e6686_2
  | _ + 3, h => absurd h (by omega)

theorem e6692 : ∀ k < 3, walkOk k (cutAt k 6692) (tgts k) (run code jumpTargets (stops k) (cutAt k 6692).i (cutAt k 6692).S) = true
  | 0, _ => e6692_0
  | 1, _ => e6692_1
  | 2, _ => e6692_2
  | _ + 3, h => absurd h (by omega)

theorem e7107 : ∀ k < 3, walkOk k (cutAt k 7107) (tgts k) (run code jumpTargets (stops k) (cutAt k 7107).i (cutAt k 7107).S) = true
  | 0, _ => e7107_0
  | 1, _ => e7107_1
  | 2, _ => e7107_2
  | _ + 3, h => absurd h (by omega)

theorem e6632 : ∀ k < 3, walkOk k (cutAt k 6632) (tgts k) (run code jumpTargets (stops k) (cutAt k 6632).i (cutAt k 6632).S) = true
  | 0, _ => e6632_0
  | 1, _ => e6632_1
  | 2, _ => e6632_2
  | _ + 3, h => absurd h (by omega)

theorem e6658 : ∀ k < 3, walkOk k (cutAt k 6658) (tgts k) (run code jumpTargets (stops k) (cutAt k 6658).i (cutAt k 6658).S) = true
  | 0, _ => e6658_0
  | 1, _ => e6658_1
  | 2, _ => e6658_2
  | _ + 3, h => absurd h (by omega)

theorem e6744 : ∀ k < 3, walkOk k (cutAt k 6744) (tgts k) (run code jumpTargets (stops k) (cutAt k 6744).i (cutAt k 6744).S) = true
  | 0, _ => e6744_0
  | 1, _ => e6744_1
  | 2, _ => e6744_2
  | _ + 3, h => absurd h (by omega)

theorem e6760 : ∀ k < 3, walkOk k (cutAt k 6760) (tgts k) (run code jumpTargets (stops k) (cutAt k 6760).i (cutAt k 6760).S) = true
  | 0, _ => e6760_0
  | 1, _ => e6760_1
  | 2, _ => e6760_2
  | _ + 3, h => absurd h (by omega)

theorem e6765 : ∀ k < 3, walkOk k (cutAt k 6765) (tgts k) (run code jumpTargets (stops k) (cutAt k 6765).i (cutAt k 6765).S) = true
  | 0, _ => e6765_0
  | 1, _ => e6765_1
  | 2, _ => e6765_2
  | _ + 3, h => absurd h (by omega)

theorem e6928 : ∀ k < 3, walkOk k (cutAt k 6928) (tgts k) (run code jumpTargets (stops k) (cutAt k 6928).i (cutAt k 6928).S) = true
  | 0, _ => e6928_0
  | 1, _ => e6928_1
  | 2, _ => e6928_2
  | _ + 3, h => absurd h (by omega)

theorem e7025 : ∀ k < 3, walkOk k (cutAt k 7025) (tgts k) (run code jumpTargets (stops k) (cutAt k 7025).i (cutAt k 7025).S) = true
  | 0, _ => e7025_0
  | 1, _ => e7025_1
  | 2, _ => e7025_2
  | _ + 3, h => absurd h (by omega)

theorem e7035 : ∀ k < 3, walkOk k (cutAt k 7035) (tgts k) (run code jumpTargets (stops k) (cutAt k 7035).i (cutAt k 7035).S) = true
  | 0, _ => e7035_0
  | 1, _ => e7035_1
  | 2, _ => e7035_2
  | _ + 3, h => absurd h (by omega)

theorem e7050 : ∀ k < 3, walkOk k (cutAt k 7050) (tgts k) (run code jumpTargets (stops k) (cutAt k 7050).i (cutAt k 7050).S) = true
  | 0, _ => e7050_0
  | 1, _ => e7050_1
  | 2, _ => e7050_2
  | _ + 3, h => absurd h (by omega)

theorem e7062 : ∀ k < 3, walkOk k (cutAt k 7062) (tgts k) (run code jumpTargets (stops k) (cutAt k 7062).i (cutAt k 7062).S) = true
  | 0, _ => e7062_0
  | 1, _ => e7062_1
  | 2, _ => e7062_2
  | _ + 3, h => absurd h (by omega)

theorem e7111 : ∀ k < 3, walkOk k (cutAt k 7111) (tgts k) (run code jumpTargets (stops k) (cutAt k 7111).i (cutAt k 7111).S) = true
  | 0, _ => e7111_0
  | 1, _ => e7111_1
  | 2, _ => e7111_2
  | _ + 3, h => absurd h (by omega)

theorem e7115 : ∀ k < 3, walkOk k (cutAt k 7115) (tgts k) (run code jumpTargets (stops k) (cutAt k 7115).i (cutAt k 7115).S) = true
  | 0, _ => e7115_0
  | 1, _ => e7115_1
  | 2, _ => e7115_2
  | _ + 3, h => absurd h (by omega)

theorem e6781 : ∀ k < 3, walkOk k (cutAt k 6781) (tgts k) (run code jumpTargets (stops k) (cutAt k 6781).i (cutAt k 6781).S) = true
  | 0, _ => e6781_0
  | 1, _ => e6781_1
  | 2, _ => e6781_2
  | _ + 3, h => absurd h (by omega)

theorem e6895 : ∀ k < 3, walkOk k (cutAt k 6895) (tgts k) (run code jumpTargets (stops k) (cutAt k 6895).i (cutAt k 6895).S) = true
  | 0, _ => e6895_0
  | 1, _ => e6895_1
  | 2, _ => e6895_2
  | _ + 3, h => absurd h (by omega)

theorem e6794 : ∀ k < 3, walkOk k (cutAt k 6794) (tgts k) (run code jumpTargets (stops k) (cutAt k 6794).i (cutAt k 6794).S) = true
  | 0, _ => e6794_0
  | 1, _ => e6794_1
  | 2, _ => e6794_2
  | _ + 3, h => absurd h (by omega)

theorem e6798 : ∀ k < 3, walkOk k (cutAt k 6798) (tgts k) (run code jumpTargets (stops k) (cutAt k 6798).i (cutAt k 6798).S) = true
  | 0, _ => e6798_0
  | 1, _ => e6798_1
  | 2, _ => e6798_2
  | _ + 3, h => absurd h (by omega)

theorem e6802 : ∀ k < 3, walkOk k (cutAt k 6802) (tgts k) (run code jumpTargets (stops k) (cutAt k 6802).i (cutAt k 6802).S) = true
  | 0, _ => e6802_0
  | 1, _ => e6802_1
  | 2, _ => e6802_2
  | _ + 3, h => absurd h (by omega)

theorem e6826 : ∀ k < 3, walkOk k (cutAt k 6826) (tgts k) (run code jumpTargets (stops k) (cutAt k 6826).i (cutAt k 6826).S) = true
  | 0, _ => e6826_0
  | 1, _ => e6826_1
  | 2, _ => e6826_2
  | _ + 3, h => absurd h (by omega)

theorem e6848 : ∀ k < 3, walkOk k (cutAt k 6848) (tgts k) (run code jumpTargets (stops k) (cutAt k 6848).i (cutAt k 6848).S) = true
  | 0, _ => e6848_0
  | 1, _ => e6848_1
  | 2, _ => e6848_2
  | _ + 3, h => absurd h (by omega)

theorem e6855 : ∀ k < 3, walkOk k (cutAt k 6855) (tgts k) (run code jumpTargets (stops k) (cutAt k 6855).i (cutAt k 6855).S) = true
  | 0, _ => e6855_0
  | 1, _ => e6855_1
  | 2, _ => e6855_2
  | _ + 3, h => absurd h (by omega)

theorem e6859 : ∀ k < 3, walkOk k (cutAt k 6859) (tgts k) (run code jumpTargets (stops k) (cutAt k 6859).i (cutAt k 6859).S) = true
  | 0, _ => e6859_0
  | 1, _ => e6859_1
  | 2, _ => e6859_2
  | _ + 3, h => absurd h (by omega)

theorem e6874 : ∀ k < 3, walkOk k (cutAt k 6874) (tgts k) (run code jumpTargets (stops k) (cutAt k 6874).i (cutAt k 6874).S) = true
  | 0, _ => e6874_0
  | 1, _ => e6874_1
  | 2, _ => e6874_2
  | _ + 3, h => absurd h (by omega)

theorem e6881 : ∀ k < 3, walkOk k (cutAt k 6881) (tgts k) (run code jumpTargets (stops k) (cutAt k 6881).i (cutAt k 6881).S) = true
  | 0, _ => e6881_0
  | 1, _ => e6881_1
  | 2, _ => e6881_2
  | _ + 3, h => absurd h (by omega)

theorem e6886 : ∀ k < 3, walkOk k (cutAt k 6886) (tgts k) (run code jumpTargets (stops k) (cutAt k 6886).i (cutAt k 6886).S) = true
  | 0, _ => e6886_0
  | 1, _ => e6886_1
  | 2, _ => e6886_2
  | _ + 3, h => absurd h (by omega)

theorem e7120 : ∀ k < 3, walkOk k (cutAt k 7120) (tgts k) (run code jumpTargets (stops k) (cutAt k 7120).i (cutAt k 7120).S) = true
  | 0, _ => e7120_0
  | 1, _ => e7120_1
  | 2, _ => e7120_2
  | _ + 3, h => absurd h (by omega)

theorem e7127 : ∀ k < 3, walkOk k (cutAt k 7127) (tgts k) (run code jumpTargets (stops k) (cutAt k 7127).i (cutAt k 7127).S) = true
  | 0, _ => e7127_0
  | 1, _ => e7127_1
  | 2, _ => e7127_2
  | _ + 3, h => absurd h (by omega)

theorem e7084 : ∀ k < 3, walkOk k (cutAt k 7084) (tgts k) (run code jumpTargets (stops k) (cutAt k 7084).i (cutAt k 7084).S) = true
  | 0, _ => e7084_0
  | 1, _ => e7084_1
  | 2, _ => e7084_2
  | _ + 3, h => absurd h (by omega)

theorem e7103 : ∀ k < 3, walkOk k (cutAt k 7103) (tgts k) (run code jumpTargets (stops k) (cutAt k 7103).i (cutAt k 7103).S) = true
  | 0, _ => e7103_0
  | 1, _ => e7103_1
  | 2, _ => e7103_2
  | _ + 3, h => absurd h (by omega)

theorem e6830 : ∀ k < 3, walkOk k (cutAt k 6830) (tgts k) (run code jumpTargets (stops k) (cutAt k 6830).i (cutAt k 6830).S) = true
  | 0, _ => e6830_0
  | 1, _ => e6830_1
  | 2, _ => e6830_2
  | _ + 3, h => absurd h (by omega)

theorem e6833 : ∀ k < 3, walkOk k (cutAt k 6833) (tgts k) (run code jumpTargets (stops k) (cutAt k 6833).i (cutAt k 6833).S) = true
  | 0, _ => e6833_0
  | 1, _ => e6833_1
  | 2, _ => e6833_2
  | _ + 3, h => absurd h (by omega)

theorem e6843 : ∀ k < 3, walkOk k (cutAt k 6843) (tgts k) (run code jumpTargets (stops k) (cutAt k 6843).i (cutAt k 6843).S) = true
  | 0, _ => e6843_0
  | 1, _ => e6843_1
  | 2, _ => e6843_2
  | _ + 3, h => absurd h (by omega)

theorem e7137 : ∀ k < 3, walkOk k (cutAt k 7137) (tgts k) (run code jumpTargets (stops k) (cutAt k 7137).i (cutAt k 7137).S) = true
  | 0, _ => e7137_0
  | 1, _ => e7137_1
  | 2, _ => e7137_2
  | _ + 3, h => absurd h (by omega)

theorem e7145 : ∀ k < 3, walkOk k (cutAt k 7145) (tgts k) (run code jumpTargets (stops k) (cutAt k 7145).i (cutAt k 7145).S) = true
  | 0, _ => e7145_0
  | 1, _ => e7145_1
  | 2, _ => e7145_2
  | _ + 3, h => absurd h (by omega)

theorem e7159 : ∀ k < 3, walkOk k (cutAt k 7159) (tgts k) (run code jumpTargets (stops k) (cutAt k 7159).i (cutAt k 7159).S) = true
  | 0, _ => e7159_0
  | 1, _ => e7159_1
  | 2, _ => e7159_2
  | _ + 3, h => absurd h (by omega)

theorem e7179 : ∀ k < 3, walkOk k (cutAt k 7179) (tgts k) (run code jumpTargets (stops k) (cutAt k 7179).i (cutAt k 7179).S) = true
  | 0, _ => e7179_0
  | 1, _ => e7179_1
  | 2, _ => e7179_2
  | _ + 3, h => absurd h (by omega)

theorem e7188 : ∀ k < 3, walkOk k (cutAt k 7188) (tgts k) (run code jumpTargets (stops k) (cutAt k 7188).i (cutAt k 7188).S) = true
  | 0, _ => e7188_0
  | 1, _ => e7188_1
  | 2, _ => e7188_2
  | _ + 3, h => absurd h (by omega)

theorem e7171 : ∀ k < 3, walkOk k (cutAt k 7171) (tgts k) (run code jumpTargets (stops k) (cutAt k 7171).i (cutAt k 7171).S) = true
  | 0, _ => e7171_0
  | 1, _ => e7171_1
  | 2, _ => e7171_2
  | _ + 3, h => absurd h (by omega)

theorem e6901 : ∀ k < 3, walkOk k (cutAt k 6901) (tgts k) (run code jumpTargets (stops k) (cutAt k 6901).i (cutAt k 6901).S) = true
  | 0, _ => e6901_0
  | 1, _ => e6901_1
  | 2, _ => e6901_2
  | _ + 3, h => absurd h (by omega)

theorem p6371 : ∀ k < 3, plainOk k (cutAt k 6371) (tgts k) [6394, 6399] (run code jumpTargets (stops k) (cutAt k 6371).i (cutAt k 6371).S) = true
  | 0, _ => p6371_0
  | 1, _ => p6371_1
  | 2, _ => p6371_2
  | _ + 3, h => absurd h (by omega)

theorem p6476 : ∀ k < 3, plainOk k (cutAt k 6476) (tgts k) [6480] (run code jumpTargets (stops k) (cutAt k 6476).i (cutAt k 6476).S) = true
  | 0, _ => p6476_0
  | 1, _ => p6476_1
  | 2, _ => p6476_2
  | _ + 3, h => absurd h (by omega)

theorem p6427 : ∀ k < 3, plainOk k (cutAt k 6427) (tgts k) [6431] (run code jumpTargets (stops k) (cutAt k 6427).i (cutAt k 6427).S) = true
  | 0, _ => p6427_0
  | 1, _ => p6427_1
  | 2, _ => p6427_2
  | _ + 3, h => absurd h (by omega)

theorem p6453 : ∀ k < 3, plainOk k (cutAt k 6453) (tgts k) [6475, 6476] (run code jumpTargets (stops k) (cutAt k 6453).i (cutAt k 6453).S) = true
  | 0, _ => p6453_0
  | 1, _ => p6453_1
  | 2, _ => p6453_2
  | _ + 3, h => absurd h (by omega)

theorem p6475 : ∀ k < 3, plainOk k (cutAt k 6475) (tgts k) [6480] (run code jumpTargets (stops k) (cutAt k 6475).i (cutAt k 6475).S) = true
  | 0, _ => p6475_0
  | 1, _ => p6475_1
  | 2, _ => p6475_2
  | _ + 3, h => absurd h (by omega)

theorem p6518 : ∀ k < 3, plainOk k (cutAt k 6518) (tgts k) [6522] (run code jumpTargets (stops k) (cutAt k 6518).i (cutAt k 6518).S) = true
  | 0, _ => p6518_0
  | 1, _ => p6518_1
  | 2, _ => p6518_2
  | _ + 3, h => absurd h (by omega)

theorem p6544 : ∀ k < 3, plainOk k (cutAt k 6544) (tgts k) [6566, 6567] (run code jumpTargets (stops k) (cutAt k 6544).i (cutAt k 6544).S) = true
  | 0, _ => p6544_0
  | 1, _ => p6544_1
  | 2, _ => p6544_2
  | _ + 3, h => absurd h (by omega)

theorem p6566 : ∀ k < 3, plainOk k (cutAt k 6566) (tgts k) [6571] (run code jumpTargets (stops k) (cutAt k 6566).i (cutAt k 6566).S) = true
  | 0, _ => p6566_0
  | 1, _ => p6566_1
  | 2, _ => p6566_2
  | _ + 3, h => absurd h (by omega)

theorem p6567 : ∀ k < 3, plainOk k (cutAt k 6567) (tgts k) [6571] (run code jumpTargets (stops k) (cutAt k 6567).i (cutAt k 6567).S) = true
  | 0, _ => p6567_0
  | 1, _ => p6567_1
  | 2, _ => p6567_2
  | _ + 3, h => absurd h (by omega)

theorem p7025 : ∀ k < 3, plainOk k (cutAt k 7025) (tgts k) [7035] (run code jumpTargets (stops k) (cutAt k 7025).i (cutAt k 7025).S) = true
  | 0, _ => p7025_0
  | 1, _ => p7025_1
  | 2, _ => p7025_2
  | _ + 3, h => absurd h (by omega)

theorem p7035 : ∀ k < 3, plainOk k (cutAt k 7035) (tgts k) [7050] (run code jumpTargets (stops k) (cutAt k 7035).i (cutAt k 7035).S) = true
  | 0, _ => p7035_0
  | 1, _ => p7035_1
  | 2, _ => p7035_2
  | _ + 3, h => absurd h (by omega)

theorem p7050 : ∀ k < 3, plainOk k (cutAt k 7050) (tgts k) [7062] (run code jumpTargets (stops k) (cutAt k 7050).i (cutAt k 7050).S) = true
  | 0, _ => p7050_0
  | 1, _ => p7050_1
  | 2, _ => p7050_2
  | _ + 3, h => absurd h (by omega)

theorem p7062 : ∀ k < 3, plainOk k (cutAt k 7062) (tgts k) [(next k).i] (run code jumpTargets (stops k) (cutAt k 7062).i (cutAt k 7062).S) = true
  | 0, _ => p7062_0
  | 1, _ => p7062_1
  | 2, _ => p7062_2
  | _ + 3, h => absurd h (by omega)

end

/-! ### The `coarsen`s' walks -/

theorem e_win : ∀ t < 3, ∀ i ∈ winI, walkOk t (cutAt t i) (tgts t) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | 0, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6399_0, e6413_0, e6416_0, e6431_0, e6433_0, e6438_0, e6441_0, e6480_0, e6486_0, e6498_0, e6504_0, e6507_0, e6522_0, e6524_0, e6529_0, e6532_0, e6571_0, e6577_0]
  | 1, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6399_1, e6413_1, e6416_1, e6431_1, e6433_1, e6438_1, e6441_1, e6480_1, e6486_1, e6498_1, e6504_1, e6507_1, e6522_1, e6524_1, e6529_1, e6532_1, e6571_1, e6577_1]
  | 2, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6399_2, e6413_2, e6416_2, e6431_2, e6433_2, e6438_2, e6441_2, e6480_2, e6486_2, e6498_2, e6504_2, e6507_2, e6522_2, e6524_2, e6529_2, e6532_2, e6571_2, e6577_2]
  | _ + 3, h, _, _ => absurd h (by omega)

theorem e_pl : ∀ t < 3, ∀ i ∈ plI, walkOk t (cutAt t i) (tgts t) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | 0, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6427_0, e6453_0, e6475_0, e6476_0, e6518_0, e6544_0, e6566_0, e6567_0]
  | 1, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6427_1, e6453_1, e6475_1, e6476_1, e6518_1, e6544_1, e6566_1, e6567_1]
  | 2, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [e6427_2, e6453_2, e6475_2, e6476_2, e6518_2, e6544_2, e6566_2, e6567_2]
  | _ + 3, h, _, _ => absurd h (by omega)

theorem v_win : ∀ t < 3, ∀ i ∈ winI, winOk (cutAt t i) (tgts t) (wOuts i) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | 0, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [v6399_0, v6413_0, v6416_0, v6431_0, v6433_0, v6438_0, v6441_0, v6480_0, v6486_0, v6498_0, v6504_0, v6507_0, v6522_0, v6524_0, v6529_0, v6532_0, v6571_0, v6577_0]
  | 1, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [v6399_1, v6413_1, v6416_1, v6431_1, v6433_1, v6438_1, v6441_1, v6480_1, v6486_1, v6498_1, v6504_1, v6507_1, v6522_1, v6524_1, v6529_1, v6532_1, v6571_1, v6577_1]
  | 2, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [v6399_2, v6413_2, v6416_2, v6431_2, v6433_2, v6438_2, v6441_2, v6480_2, v6486_2, v6498_2, v6504_2, v6507_2, v6522_2, v6524_2, v6529_2, v6532_2, v6571_2, v6577_2]
  | _ + 3, h, _, _ => absurd h (by omega)

theorem l_win : ∀ t < 3, ∀ i ∈ winI, lkOk t (cutAt t i) (tgts t) (lkS t i) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | 0, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6399_0, l6413_0, l6416_0, l6431_0, l6433_0, l6438_0, l6441_0, l6480_0, l6486_0, l6498_0, l6504_0, l6507_0, l6522_0, l6524_0, l6529_0, l6532_0, l6571_0, l6577_0]
  | 1, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6399_1, l6413_1, l6416_1, l6431_1, l6433_1, l6438_1, l6441_1, l6480_1, l6486_1, l6498_1, l6504_1, l6507_1, l6522_1, l6524_1, l6529_1, l6532_1, l6571_1, l6577_1]
  | 2, _, i, hi => by
    simp only [winI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6399_2, l6413_2, l6416_2, l6431_2, l6433_2, l6438_2, l6441_2, l6480_2, l6486_2, l6498_2, l6504_2, l6507_2, l6522_2, l6524_2, l6529_2, l6532_2, l6571_2, l6577_2]
  | _ + 3, h, _, _ => absurd h (by omega)

theorem l_pl : ∀ t < 3, ∀ i ∈ plI, lkOk t (cutAt t i) (tgts t) (lkS t i) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | 0, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6427_0, l6453_0, l6475_0, l6476_0, l6518_0, l6544_0, l6566_0, l6567_0]
  | 1, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6427_1, l6453_1, l6475_1, l6476_1, l6518_1, l6544_1, l6566_1, l6567_1]
  | 2, _, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [l6427_2, l6453_2, l6475_2, l6476_2, l6518_2, l6544_2, l6566_2, l6567_2]
  | _ + 3, h, _, _ => absurd h (by omega)


end ProverAsm.Bus.X64.Products.RL.B
