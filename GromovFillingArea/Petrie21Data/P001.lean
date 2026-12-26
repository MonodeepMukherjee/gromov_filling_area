/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Walk

/-!
# Certificates of the Petrie-cube calibration, part 1

Each entry is a node of the search tree of `GromovFillingArea.Petrie21Walk`: the letters of the
merged word from the first one to the last one, which is the top of the tree. It comes with the
packed diagonals of the canonical words below it, in depth-first order; see
`Petrie21Psd.diag` for the format. -/

set_option Elab.async false

@[expose] public section

namespace Petrie21Calibration

/-- Nodes of part 1, piece 0, with their certificates. -/
def data1_0 : List (List ℕ × List ℕ) := [
  ([9, 9, 8, 8, 8, 8, 8, 9], []),
  ([8, 8, 9, 8, 8, 8, 8, 9], [
  0x59e02da116890b4445b422cf017410bd90582e2d1914670a8705db22b26176c0a870519c2d19160b0bd945d05,
      0x1702cc598a414c2c85b8c716e2d8538a91782b45a0a91482d4598bf182,
  0x57c82d5a14760a3b45ab62bfa187b0c40858ee2de914808a9745e062a4717818a97452002de7163a8c40861ed,
  0x574a2982147a8b34859e42f8718190bf4059ee2d55148c8a95c5b202b6417918a95053362d7016da8c7a85bc9,
  0x50dc2966165c8b13860462ebb17700c09c58722d4814828a6945e082b6517798ab1452262e9a173b8bae05c6b,
      0x1362d4590be17a2d85e8be1642d44d8a91782b45f8aa1542fc568bc152])]

theorem data1_0_ok : data1_0.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 1, with their certificates. -/
def data1_1 : List (List ℕ × List ℕ) := [
  ([9, 8, 9, 8, 8, 8, 8, 9], []),
  ([8, 9, 9, 8, 8, 8, 8, 9], []),
  ([9, 9, 9, 8, 8, 8, 8, 9], [])]

theorem data1_1_ok : data1_1.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 2, with their certificates. -/
def data1_2 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 8, 8, 9, 8, 8, 8, 9], [
  0x5acc2d0c16920b4305acc2d3917450bd5859542ca915098abe457242b92157c8a84c59522caa17ab0ba285a73,
      0x1762c85a0a413c2d45c0c81722d4560ad1602bc4e8aa1682d0608bc178,
  0x58b42cbc147c8a39059ca2c8918868c3d85a0c2d7515220acf057a02ab5158e8a92c59b02d7617d78c0885f61,
      0x16028c520b31642fc600bf16c2cc548ac1502bc568a916a2d0620c4164,
  0x51e028e116688b1085fd62ed7176e8c08859ae2ce4151d8a96457662bdd15920ab2859dc2e2e18e50b78859c3,
      0x13a2cc590be17a2d85e8be1682d04f8ad15e2bc578aa1722f45d8b9148,
      0x1442c4588ae14a2d85d8c91762d8528ae1622c4510ac1762f85f0bb158]),
  ([9, 8, 8, 8, 8, 9, 8, 8, 8, 9], [
      0x16a2e0640b816a29c550bc1602d8580ae1622c4570b016c2c05e0aa14e,
  0x59902c4b17c78ba785bda2df0174f0bdf859b42c5215230aca8575c2c4d15a50aed45e4c2be0177d0a94c51f9,
      0x1702b85f0aa1402dc5c8c81742d0568ae1602c8500b017c2c0600ab156,
  0x575e2be915b20a9d05ac02d35188f8c47c5a6a2d60153a0ad9057d22baf15b70af905e942c9f17a50af9056dd]),
  ([9, 8, 8, 8, 9, 8, 8, 8, 9], [
  0x58a82f76175d8b5885cbc2d62175d8bdd858a82cda15270ac70589c2bda16460b23057b42c4e158e0a93859b5,
      0x16c2ec5d0a51422d45c8c81722d4568ae1662c4520b31622c8580ab176,
  0x567a2f2115468a4bc5ba62cac18978c44059d22da0153b0ad58590a2b3916598b2f858062d1115b80afb85ea3,
      0x1582b4550b416a2fc608bf16a2d0550ad1582c0598b31642c8598b3160])]

theorem data1_2_ok : data1_2.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 3, with their certificates. -/
def data1_3 : List (List ℕ × List ℕ) := [
  ([9, 8, 8, 9, 8, 8, 8, 9], []),
  ([8, 9, 8, 9, 8, 8, 8, 9], []),
  ([9, 9, 8, 9, 8, 8, 8, 9], [])]

theorem data1_3_ok : data1_3.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 4, with their certificates. -/
def data1_4 : List (List ℕ × List ℕ) := [
  ([8, 8, 9, 9, 8, 8, 8, 9], []),
  ([9, 8, 9, 9, 8, 8, 8, 9], [])]

theorem data1_4_ok : data1_4.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 5, with their certificates. -/
def data1_5 : List (List ℕ × List ℕ) := [
  ([8, 9, 9, 9, 8, 8, 8, 9], []),
  ([9, 9, 9, 9, 8, 8, 8, 9], []),
  ([7, 8, 8, 8, 8, 8, 8, 9, 8, 8, 9], [])]

theorem data1_5_ok : data1_5.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 6, with their certificates. -/
def data1_6 : List (List ℕ × List ℕ) := [
  ([8, 8, 8, 8, 8, 8, 8, 9, 8, 8, 9], [
  0x59522d1b168d8b2a45b5e2d48173c0bfc058842dee157b09f04581427c1157b0b7b858842ff0173c0b5205b5f,
      0x16e2c4598a114c2d05b8ca16e2e4578a0162280520b81643005e0b617a,
      0x15e2cc5209a16c2cc620c61642ec568a0162254568b916430c5d8bc182,
      0x15a28c518b01682fc600c11682e0560a0154280568b8168304600bf168,
  0x507a28f516658aeb860422ee217658c2d458ea2e23158e09bb45880280815950bae4592a319118800b25c5ac9,
      0x14a2845909d1602e85c0cd1702e85809d164284528bc16631c638b3178]),
  ([9, 8, 8, 8, 8, 8, 8, 9, 8, 8, 9], [
      0x1342cc590bd17a2d85e8c01642e0510a0162280578b91703285b8b414c,
      0x13e2c4580ab15a2d85d0cb1722ec540a1166284548ba17232c5d0b515a,
      0x12c2cc508a517a2d0640c81682f4528a1166258588bb1723385c8bb162]),
  ([9, 8, 8, 8, 8, 8, 9, 8, 8, 9], [
  0x58222c5a17c38b97c5c082dfa17438c05859082d86158f89fac5858288415a60be405d762f3017100a43c52ed,
      0x16a2b85e8a81502dc5b8ca1722e4580a0162288530bf1782f45d8a5158,
      0x1582c0570a116e2d4620c71682ec568a1164260570bf1783005d0ab160,
      0x156280568b716a308600c216a2dc568a015628c570bf17c2f85f8ae146]),
  ([9, 8, 8, 8, 8, 9, 8, 8, 9], [
      0x16a3205c0b31522945c8bd1682fc570a2166284598bb15e2fc548a716e,
  0x586e3118188c0b0dc5c2c293b153b0beec55a4309e16698a0d45b14283516698c27855a42fbb153b0a4ec5c2d,
  0x573c2f8117590b4c85ccc2d6b17528c03457d22e26159809f8c59882807164b0c1b856ee2f93151e8a4385a9f,
      0x1662ec5c8a31522d45c0ca16e2e8580a0168284558c215e2fc560a5176,
      0x1542f45509c1722cc628c71642f0570a116825c598c315e308550ab17e,
      0x1522b4550b216e2fc608c11682e4568a015c284598c21622fc578ae164,
  0x4e5e2b55172d0b0cc61a22efb177d8c34458662e5a15aa89cbc59fe285116628c4dc5794313716628a14459ff])]

theorem data1_6_ok : data1_6.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 7, with their certificates. -/
def data1_7 : List (List ℕ × List ℕ) := [
  ([9, 8, 8, 8, 9, 8, 8, 9], [
      0x18e2e05a89f14e2d45c0c51722ec580a3166298538b61622c0568b6174,
  0x61c6312d16578b48c5342294417238bb145da82fbb15b60a4cc58e4297d16c08b19c58322bef15308b6a85a67,
  0x5f7e305517f58b2f85b0a2952153c8ba50576430bd16668a32c5a24298516db0b5c855222be4153c8b4805b51,
  0x60542f0317818c0a859e62d1615308ad7057ee2d6816c58a7c0590429f016c58b5a057ee2b5c15308b45859e7,
  0x5e302ea816b30b6a05b962d72174b8bf5458c22e28158e0a1c05890294c16b30b48057a82bb6151d0b390599b,
      0x1822e05a0a514e2d45c0c91702e8580a3164298568b51602bc560b5172,
      0x1702e85289e16c2cc628c71662f0568a316426c5b0b51602c8550ba17a,
      0x16e2a8528b4168300608c11682e4568a21582985b0b51642c0578bd160,
  0x554a2a7a16868b274607c2f1117798c36459222e5a15a109f7058fc299116c80b770583a2d49165d0b08858e9,
      0x15e29c598a11602ec5c8cd1722ec580a116629c578b81622d85b0b1170,
      0x1482e4598c117c2dc5f0c11662e4520a31642985c8b616c2e4530b2146,
      0x1502dc588af15a2d85d8cb1742ec548a416829c598b716e2e8548b4152]),
  ([8, 9, 8, 8, 9, 8, 8, 9], [
  0x5cc02d6f16e78b3805b9e2d6f17300c05058e62e1015d789ff45b282a2a15150b6504ffa2baf17080b1cc6029,
      0x17c2cc5b0a214e2d45b0ca1702e8590a116e2a4500b71422bc5d8b318e,
      0x16a2d45389b16c2cc620c71662f0580a116e278548b71422c85d0b9194,
  0x5a38294d14d70b18c5a5a3004181e8c2485a922e3e15f78a14858822a6f15350b71051982c0b17dc0bbfc5edd,
  0x53e2294116ba8af6c60862f1417790c36c59382e3e15e789da05b9c2a6915288b934508e2d4518480aecc5f87,
      0x1582885a89e1622ec5c0cd1722e85909f1702a8508ba1442d8628b018c,
      0x14c2dc5e0c81782dc530b11642dc560a81742b8570ba1502b05b8b2162,
      0x1422d05a0bd17c2dc5f0c11662e4530a116e2a8560b814c2e45a8b0160,
      0x14c2c8598ac15c2d85d0cb1742ec558a21722a8520b91502e85c8b216e,
      0x13a2d0520a517a2d4640c816a2f4540a2172280568b91502f05b8b7174,
  0x5b822caa181c0ba585c522e29174b0c0e059542dc115ec0a0c45b6a2aeb15388bc9054e22aeb16da8a0c457b1,
      0x1782c0600a91502dc5b0cb1722e4598a216e2b0510be1562b05d0a216c,
      0x1662c4588a21702d8628c81682f0580a2170288550be1562bc5c0a7172,
  0x58f8287e160a8b84c5b0630ba18398c2e85b062e13160a8a1f858f82b30155c0bd4056782b3c17a80aae05661])]

theorem data1_7_ok : data1_7.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 8, with their certificates. -/
def data1_8 : List (List ℕ × List ℕ) := [
  ([9, 9, 8, 8, 9, 8, 8, 9], []),
  ([8, 8, 9, 8, 9, 8, 8, 9], [])]

theorem data1_8_ok : data1_8.all checkNode = true := by decide +kernel

/-- Nodes of part 1, piece 9, with their certificates. -/
def data1_9 : List (List ℕ × List ℕ) := [
  ([9, 8, 9, 8, 9, 8, 8, 9], []),
  ([8, 9, 9, 8, 9, 8, 8, 9], []),
  ([9, 9, 9, 8, 9, 8, 8, 9], [])]

theorem data1_9_ok : data1_9.all checkNode = true := by decide +kernel

/-- Nodes of part 1 with their certificates. -/
def data1 : List (List ℕ × List ℕ) :=
  data1_0 ++ data1_1 ++ data1_2 ++ data1_3 ++ data1_4 ++ data1_5 ++ data1_6 ++ data1_7 ++
    data1_8 ++ data1_9

/-- Every node of part 1 passes its walk. -/
theorem data1_ok : data1.all checkNode = true := by
  simp only [data1, List.all_append, data1_0_ok, data1_1_ok, data1_2_ok, data1_3_ok,
    data1_4_ok, data1_5_ok, data1_6_ok, data1_7_ok, data1_8_ok, data1_9_ok,
    Bool.and_self]

end Petrie21Calibration
